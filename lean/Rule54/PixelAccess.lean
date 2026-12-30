import WindowPrinter

/-! Indexed access to the actual colours of the initial plane. The
table, vertical coordinate and all moduli are fixed before the input. -/
namespace CA.Weak.Literal
open Detector.Loader InstanceBinary

private theorem lookupBool {f : Bits → Nat → Bool} (hf : TestBit f)
    (g : Bool → Bits → Nat → Bool) (hg : ∀ b, TestBit (g b)) :
    TestBit (fun v i => g (f v i) v i) := by
  apply (hf.ite (hg true) (hg false)).congr
  intro v i
  cases f v i <;> rfl

/-- A fixed table may branch on a computed residue. -/
private theorem lookupIndex {n : Int} {x : Bits → Nat → Index n}
    (hx : Signed (fun v i => (x v i).val)) (g : Index n → Bits → Nat → Bool)
    (hg : ∀ j, TestBit (g j)) : TestBit (fun v i => g (x v i) v i) := by
  let js : List (Index n) := List.ofFn fun j : Fin n.toNat =>
    ⟨(j.val:Int), by have := j.isLt; omega⟩
  have all (j : Index n) : j ∈ js := by
    have := j.property
    apply List.mem_ofFn.mpr
    exact ⟨⟨j.val.toNat, by omega⟩, Subtype.ext (Int.toNat_of_nonneg this.1)⟩
  let test := fun (j : Index n) v i => decide ((x v i).val = j.val) && g j v i
  apply (TestBit.any js (test := test) fun j =>
    (hx.equal (Signed.const j.val)).and (hg j)).congr
  intro v i
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,← Subtype.ext_iff]
  exact ⟨fun ⟨_,_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,all _,rfl,h⟩⟩

/-- All three lists are readable. Both period lengths are constants.
The middle length is the sole variable cut. -/
structure Readable (a : Bits → Words) : Prop where
  left : Generates (fun v => List.ofFn (a v).left)
  middle : Generates (fun v => List.ofFn (a v).middle)
  right : Generates (fun v => List.ofFn (a v).right)
  l : ∀ v, (a v).l = (a []).l
  r : ∀ v, (a v).r = (a []).r

theorem Readable.constant (a : Words) : Readable (fun _ => a) :=
  ⟨.fixed _,.fixed _,.fixed _,fun _ => rfl,fun _ => rfl⟩

private theorem periodicDigit {k : Bits → Nat} (a : ∀ v, Fin (k v + 1) → Bool)
    (h : Generates (fun v => List.ofFn (a v))) (hk : ∀ v, k v = k [])
    {x : Bits → Nat → Nat} (hx : Access x) :
    TestBit (fun v i => a v (Fin.ofNat _ (x v i))) := by
  apply (h.peek (hx.mod (k []+1) (Nat.succ_pos _))).congr
  intro v i
  rw [← hk v]
  simp only [digit,List.getElem?_ofFn,dif_pos (Nat.mod_lt _ (Nat.succ_pos _)),Option.getD_some]
  rfl

theorem Readable.read {a : Bits → Words} (ha : Readable a)
    {x : Bits → Nat → Int} (hx : Signed x) :
    TestBit (fun v i => (a v).read (x v i)) := by
  have len : Access (fun v _ => (a v).m) := by
    simpa only [List.length_ofFn] using ha.middle.length
  have offset := (hx.sub (Signed.const 4)).toNat
  have left := periodicDigit (k := fun v => (a v).l) (fun v => (a v).left)
    ha.left ha.l ((Signed.const 3).sub hx).toNat
  have right := periodicDigit (k := fun v => (a v).r) (fun v => (a v).right)
    ha.right ha.r (offset.sub len)
  apply (((Signed.const 3).lt hx).ite
    ((offset.lt len).ite (ha.middle.peek offset) right) left).congr
  intro v i
  simp only [Words.read,digit,List.getElem?_ofFn,decide_eq_true_eq]
  by_cases e : x v i ≤ 3
  · rw [if_neg (by omega), if_pos e]
  rw [if_pos (by omega),if_neg e]
  split <;> rfl

open Rectangles.Window

private theorem stamp (s : Stamp) (a : Bits → Rule54.Row)
    (ha : ∀ {x : Bits → Nat → Int}, Signed x → TestBit (fun v i => a v (x v i))) :
    Query (fun v => s.paint (a v)) := by
  intro x hx y
  let source (z : Int) := if s.mirror then -(z/s.w) else z/s.w
  have col : Signed (fun v i => source (x v i)) := by
    unfold source
    cases h : s.mirror
    · exact hx.div _ s.hw
    · exact (hx.div _ s.hw).neg
  let color := fun (b c d : Bool) (j : Index s.period) (k : Index s.w) =>
    s.pixel b c d j k (level s.shape s.h s.hh y)
  let j := fun v i => residue (source (x v i)) s.period s.hp
  let k := fun v i => residue (x v i) s.w s.hw
  refine lookupBool (ha (col.sub (Signed.const 1))) (fun b v i =>
    color b (a v (source (x v i))) (a v (source (x v i)+1)) (j v i) (k v i)) ?_
  intro b
  refine lookupBool (ha col) (fun c v i =>
    color b c (a v (source (x v i)+1)) (j v i) (k v i)) ?_
  intro c
  refine lookupBool (ha (col.add (Signed.const 1))) (fun d v i =>
    color b c d (j v i) (k v i)) ?_
  intro d
  refine lookupIndex (x := j) (col.mod _ s.hp) (fun p v i => color b c d p (k v i)) ?_
  intro p
  exact lookupIndex (x := k) (hx.mod _ s.hw) (fun q _ _ => color b c d p q)
    (fun _ => .const _)

theorem Readable.query {a : Bits → Words} (ha : Readable a) (w : WindowStamp) :
    Query (fun v => w.paint (a v).read) := by
  have main : Query (fun v => w.s.paint (a v).read) := stamp w.s _ ha.read
  have blank : Query (fun _ => w.s.paint (fun _ => false)) := stamp w.s (fun _ _ => false) (fun _ => .const _)
  intro x hx y
  unfold WindowStamp.paint
  cases w.interval with
  | none => exact main hx y
  | some o =>
    by_cases h : o.1 ≤ y ∧ y ≤ o.2
    · simpa only [Band.splice, if_pos h] using main hx y
    · simpa only [Band.splice, if_neg h] using blank hx y

open Rule54Lean SourceMachine UniversalCheckpoint AlarmMachine

private theorem tape {t : Bits → Tape}
    (hl : Generates (fun v => (t v).left)) (hr : Generates (fun v => (t v).right))
    (hh : ∀ v, (t v).head = false) {x : Bits → Nat → Int} (hx : Signed x) :
    TestBit (fun v i => atSquare (t v) (x v i)) := by
  have l := hl.peek (hx.negative.sub (Access.const 1))
  have r := hr.peek (hx.toNat.sub (Access.const 1))
  apply ((hx.lt (Signed.const 0)).ite l
    ((hx.equal (Signed.const 0)).ite (.const false) r)).congr
  intro v i
  cases x v i with
  | ofNat n => cases n with
    | zero => simp [atSquare,hh]
    | succ n => simp [atSquare,digit,show ¬ (n : Int)+1 < 0 by omega,show (n:Int)+1 ≠ 0 by omega]
  | negSucc n => simp [atSquare,digit,show (-Int.negSucc n).toNat = n+1 by rfl]

def alarmPlane (w : Int) (ψ : Cell → Int → Int → Bool) {n : Nat}
    (M : Tag.Machine (Fin n)) (i : Fin n) (v : Bits) : Config Bool :=
  enc w ψ (Alarm.seed blank (start ⟨n,M,i,inputTape v⟩))

theorem alarmQuery {w : Int} (hw : 0 < w) (ψ : Cell → Int → Int → Bool) {n : Nat}
    (M : Tag.Machine (Fin n)) (i : Fin n) {f : Bits → Bits} (hf : Generates f) :
    Query (fun v => alarmPlane w ψ M i (f v)) := by
  intro x hx y
  let t := fun v => initialTape M (i,inputTape (f v))
  have l : Generates (fun v => (t v).left) := by
    simp only [t,left_fixed]
    exact .fixed _
  have atBit := tape (t:=t) l ((generates_right M i).comp hf) (fun _ => rfl)
    ((hx.div w hw).sub (Signed.const 0))
  let pixel (j : Index w) (b head : Bool) :=
    ψ (if y/w = 0 then (b, if head then some 0 else none) else blank) j.val (y%w)
  let ix := fun v j => residue (x v j) w hw
  have sample (j : Index w) : TestBit (fun v k => pixel j
      (atSquare (t v) (x v k/w - 0)) (decide (x v k/w = 0))) := by
    refine lookupBool atBit (fun b v k => pixel j b (decide (x v k/w = 0))) ?_
    intro b
    exact lookupBool ((hx.div _ hw).equal (Signed.const 0))
      (fun flag _ _ => pixel j b flag) (fun _ => .const _)
  apply (lookupIndex (x := ix) (hx.mod _ hw) _ sample).congr
  intro v k
  simp only [pixel,decide_eq_true_eq,ix,residue,alarmPlane,enc,Alarm.seed,AlarmMachine.start,row,t]

end CA.Weak.Literal
