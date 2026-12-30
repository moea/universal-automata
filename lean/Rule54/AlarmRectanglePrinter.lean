import AlarmRectangles

/-! Print the five literal rectangles of an intrinsic host on the same
one-work-tape model as Theorem L. Only the right tape, east cut, middle
width and the middle tile's rows vary with the input. -/
namespace CA.Weak.Rectangles
open Rule54Lean SourceMachine UniversalCheckpoint AlarmMachine InstanceBinary Detector.Loader

private theorem flatten_rows {h : Nat} (f : Fin h → Bits → Bits)
    (hf : ∀ j, Generates (f j)) :
    Generates (fun v => (List.ofFn (fun j => f j v)).flatten) := by
  induction h with
  | zero => exact Generates.fixed []
  | succ h ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact (hf 0).append (ih (fun j => f j.succ) (fun j => hf j.succ))

private theorem repeated (k : Nat) {f : Bits → Bits} (hf : Generates f) :
    Generates (fun v => List.replicate ((f v).length*k) false) := by
  have eq (xs : Bits) : List.replicate (xs.length*k) false =
      xs.flatMap (fun _ => List.replicate k false) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,←List.replicate_append_replicate,ih,List.flatMap_cons]
  simp only [eq]
  exact hf.expand _

private theorem east_tag {f : Bits → Bits} (hf : Generates f) :
    Generates (fun v => endpoint (some ((f v).length : Int))) := by
  have eq (k : Nat) : endpoint (some (k:Int)) = [false,false] ++ gamma (k+1) := by
    simp [endpoint]
  simp only [eq]
  exact (Generates.fixed _).append hf.gamma_length

private theorem positive_length {f : Bits → Bits} (hf : Generates f)
    (pos : ∀ v, 0 < (f v).length) : Generates (fun v => gamma (f v).length) := by
  have h (v : Bits) : (f v).tail.length+1 = (f v).length := by
    rw [List.length_tail]; have := pos v; omega
  simpa only [h] using hf.tail.gamma_length

private theorem linear {f : Bits → Bits} (hf : Generates f) :
    ∃ C : Nat, ∀ v, (f v).length ≤ C*(v.length+1) := by
  obtain ⟨p,c,P⟩ := hf
  refine ⟨c+1,fun v => ?_⟩
  have h : 1 ≤ (c+1)*(v.length+1) := by rw [Nat.succ_mul]; omega
  exact (P v _ (by rw [Nat.succ_mul]; omega) h).bound h

namespace Strip
variable (w : Nat) (ψ : Cell → Int → Int → Bool)

/-- Fixed program and initial head. The right ray may be any generated
list, including an empty one. -/
theorem generates (hw : 0 < w) (l : Bits) (b : Bool) {f : Bits → Bits} (hf : Generates f) :
    Generates (fun v => serialize (rectangles w ψ ⟨l,b,f v⟩)) := by
  let tape := fun v => (⟨l,b,f v⟩ : Tape)
  let c := fun v => picture w ψ (cells (tape v))
  have rows : Generates (fun v => (c v).rows.flatten) := by
    apply flatten_rows (fun j : Fin w => fun v =>
      (cells (tape v)).flatMap (scan w ψ j.val))
    intro j
    simp only [cells,tape,List.flatMap_cons,List.flatMap_map,List.flatMap_append]
    exact (Generates.fixed _).append ((hf.expand _).append (Generates.fixed _))
  have width : Generates (fun v => gamma (c v).width) := by
    have h := repeated w (((Generates.fixed [b]).append hf).append (Generates.fixed l))
    have hpos (v : Bits) : 0 < (List.replicate (([b] ++ f v ++ l).length*w) false).length := by
      rw [List.length_replicate]; exact Nat.mul_pos (by simp) hw
    have eq (v : Bits) : (c v).width = ([b] ++ f v ++ l).length*w := by
      simp only [c,picture,cells,tape,List.length_map,List.length_append,List.length_cons,
        List.length_reverse,List.length_nil]
      congr 1; omega
    simpa only [eq,List.length_replicate] using positive_length h hpos
  have right : Generates (fun v => endpoint (some (east w (tape v)))) := by
    have h := east_tag (repeated w ((Generates.fixed [b]).append hf))
    simpa only [east,tape,List.length_replicate,List.length_append,List.length_singleton,
      Nat.add_comm 1,Int.natCast_mul,Int.natCast_add,Int.natCast_one] using h
  let background := picture w ψ [blank]
  have last : Generates (fun v =>
      Rectangle.bits ⟨some (west w (tape v)),some (east w (tape v)),some 0,some w,c v⟩) :=
    ((((((Generates.fixed (endpoint (some (west w ⟨l,b,[]⟩)))).append right).append
      (Generates.fixed (endpoint (some 0)))).append (Generates.fixed (endpoint (some w)))).append
      width).append (Generates.fixed (gamma w))).append rows
  have side : Generates (fun v =>
      Rectangle.bits ⟨some (east w (tape v)),none,some 0,some w,background⟩) :=
    (((((right.append (Generates.fixed (endpoint none))).append
      (Generates.fixed (endpoint (some 0)))).append (Generates.fixed (endpoint (some w)))).append
      (Generates.fixed (gamma background.width))).append (Generates.fixed (gamma w))).append
      (Generates.fixed background.rows.flatten)
  let first : Rectangle := ⟨none,none,none,some 0,background⟩
  let second : Rectangle := ⟨none,none,some w,none,background⟩
  let third : Rectangle := ⟨none,some (west w ⟨l,b,[]⟩),some 0,some w,background⟩
  exact (Generates.fixed (gamma 5)).append ((Generates.fixed first.bits).append
    ((Generates.fixed second.bits).append ((Generates.fixed third.bits).append
    (side.append (last.append (Generates.fixed []))))))

variable {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)

def output (v : Bits) : List Rectangle :=
  rectangles w ψ (initialTape M (i,inputTape v))

theorem printable (hw : 0 < w) : Generates (fun v => serialize (output w ψ M i v)) := by
  have shape (v : Bits) : initialTape M (i,inputTape v) =
      ⟨machineLeft M,false,(initialTape M (i,inputTape v)).right⟩ := by
    rw [← left_fixed M (i,inputTape v)]
    rfl
  have eq : (fun v => serialize (output w ψ M i v)) = (fun v =>
      serialize (rectangles w ψ ⟨machineLeft M,false,(initialTape M (i,inputTape v)).right⟩)) :=
    funext (fun v => congrArg (fun t => serialize (rectangles w ψ t)) (shape v))
  rw [eq]
  exact generates w ψ hw _ _ (generates_right M i)

end Strip

/-- A literal rectangle output theorem for any intrinsically universal
binary host. The transducer is fixed per machine and initial state.
The test, collinear pattern and periodic exterior are fixed per host. -/
theorem intrinsic {r : Rule} (h : IntrinsicallyUniversal r.ca) :
    ∃ (w D : Int) (a b : Bool) (t : Test) (background : Config Bool),
      0 < w ∧ 0 < D ∧ a ≠ b ∧ t.Three ∧ Alarm.Periodic w background ∧
      ∀ {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n),
        ∃ (f : Bits → Bits) (B : Nat), Detector.TM.TuringLogspace f ∧
          ∀ v, (f v).length ≤ B*(v.length+1) ∧
            ∃ rs c, rs.length = 5 ∧ f v = serialize rs ∧ Represents rs c ∧
              Alarm.Outside c background ∧
              let z : Instance := ⟨n,M,i,inputTape v⟩
              (z.halts ↔ t.onGrid r c) ∧
              (z.halts ↔ ∃ (k : Nat) (x y : Int), ∀ p ∈ FourCells.stamps D a b,
                iter r.ca.step k c (x+p.1) (y+p.2.1) = p.2.2) := by
  obtain ⟨w,D,ψ,a,b,t,hw,hd,ne,three,per,out,obs⟩ := FourCells.both h
  refine ⟨w,D,a,b,t,_,hw,hd,ne,three,per,fun {n} M i => ?_⟩
  have pos : 0 < w.toNat := by omega
  have gen := Strip.printable w.toNat ψ M i pos
  obtain ⟨B,len⟩ := linear gen
  refine ⟨_, B, gen.printable.to_turing, fun v => ⟨len v,
    Strip.output w.toNat ψ M i v,_,rfl,rfl,?_,out ⟨n,M,i,inputTape v⟩,
    obs ⟨n,M,i,inputTape v⟩⟩⟩
  have rep := Strip.represents w.toNat ψ pos (initialTape M (i,inputTape v))
  rw [Int.toNat_of_nonneg (Int.le_of_lt hw)] at rep
  exact rep

end CA.Weak.Rectangles
