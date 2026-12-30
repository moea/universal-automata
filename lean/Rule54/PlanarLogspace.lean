import LoaderAlignment
import PlanarRows
import ObserverCounts
import AlarmPrinter

/-! One logspace transducer and three fixed observers on the same plane.
The transcript is a self-delimiting three-word packet. A fixed finite
table expands it at each site. The conversion of this representation
to literal tiled rectangles is described in Appendix D of the pattern occurrence paper. -/
namespace CA.Weak.Planar
open Rule54Lean Detector Detector.Loader Alarm AlarmMachine

/-- The decoder is independent of the input and even of the source
machine. Both table domains are finite. -/
inductive Decoder where
  | window (w : WindowStamp)
  | blocks (w : Int) (hw : 0 < w) (table : Cell → Index w → Index w → Bool)

def Decoder.plane : Decoder → List Bool → Config Bool
  | .window w, bits => w.paint (Words.restore (unpack bits)).read
  | .blocks w hw table, bits => fun x y =>
    table (seed blank (FourCells.decode bits) (x/w) (y/w)) (residue x w hw) (residue y w hw)

/-- Height is bounded by a constant and width is linear in the input.
The empty input supplies a common reference with all phases fixed. -/
def LinearChanges (c : List Bool → Config Bool) : Prop :=
  ∃ C : Nat, ∀ (v : List Bool) (x y : Int),
    x < -(C:Int)*(v.length+1) ∨ (C:Int)*(v.length+1) < x ∨ y < -(C:Int) ∨ (C:Int) < y →
    c v x y = c [] x y

def Both (fixed : Prop) (r : Rule) : Prop :=
  ∃ (d : Decoder) (t : Test) (l : List (Int × Int × Bool)),
    t.Three ∧ 0 < l.length ∧ l.length ≤ 12 ∧
    ∀ {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n),
      ∃ f, TM.TuringLogspace f ∧
      (∃ B : Nat, ∀ v : List Bool, (f v).length ≤ B*(v.length+1)) ∧
      (fixed → LinearChanges (d.plane ∘ f)) ∧
      ∀ v : List Bool,
        let c := d.plane (f v)
        let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape v)
        (halt ↔ t.onGrid r c) ∧ (halt ↔ ∃ (k : Nat) (x y : Int), ∀ p ∈ l,
          iter r.ca.step k c (x+p.1) (y+p.2.1) = p.2.2)

/-- The square and both smaller tests refer to the same decoded input. -/
def FilledAt (k : Nat) (fixed : Prop) (r : Rule) : Prop :=
  ∃ (d : Decoder) (t : Test) (l : List (Int × Int × Bool)) (N : Int) (H : Config Bool),
    t.Three ∧ 0 < l.length ∧ l.length = k ∧ 0 < N ∧
    ∀ {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n),
      ∃ f, TM.TuringLogspace f ∧
      (∃ B : Nat, ∀ v : List Bool, (f v).length ≤ B*(v.length+1)) ∧
      (fixed → LinearChanges (d.plane ∘ f)) ∧
      ∀ v : List Bool,
        let c := d.plane (f v)
        let halt := ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape v)
        (halt ↔ t.onGrid r c) ∧ (halt ↔ ∃ (k : Nat) (x y : Int), ∀ p ∈ l,
          iter r.ca.step k c (x+p.1) (y+p.2.1) = p.2.2) ∧
        (halt ↔ SquareHit r c N H)

def Filled (fixed : Prop) (r : Rule) : Prop := ∃ k, k ≤ 12 ∧ FilledAt k fixed r

/-- Account for the neighbours used by the window and for reflection. -/
private theorem horizontal (w : WindowStamp) (a b : Rule54.Row) (m x y : Int)
    (same : ∀ i, i ≤ 3 ∨ m ≤ i → a i = b i)
    (far : x < -((m+2)*w.s.w) ∨ (m+2)*w.s.w < x) :
    w.paint a x y = w.paint b x y := by
  have f : x/w.s.w < -(m+2) ∨ m+2 ≤ x/w.s.w := by
    rw [← Int.neg_mul] at far
    exact far.imp (Int.ediv_lt_of_lt_mul w.s.hw)
      (fun h => Int.le_ediv_of_mul_le w.s.hw (Int.le_of_lt h))
  have e : w.s.paint a x y = w.s.paint b x y := by
    let i := if w.s.mirror then -(x/w.s.w) else x/w.s.w
    have h : i ≤ -m-1 ∨ m+1 ≤ i := by unfold i; split <;> omega
    simp only [Stamp.paint]
    rw [same (i-1) (by omega),same i (by omega),same (i+1) (by omega)]
  unfold WindowStamp.paint
  cases w.interval with
  | none => exact e
  | some p => simp only [Band.splice,e]

theorem changes (w : WindowStamp) (out : PlanarRows.Exterior w.paint)
    (a : List Bool → Rule54.Row) (B : Nat)
    (same : ∀ v x, x ≤ 3 ∨ (B:Int)*(v.length+1) ≤ x → a v x = a [] x) :
    LinearChanges (fun v => w.paint (a v)) := by
  obtain ⟨lo,hi,band⟩ := out
  let C := max (max (-lo) hi) (((B:Int)+2)*w.s.w)
  have hw := w.s.hw
  have h := Int.mul_le_mul_of_nonneg_right (show (2:Int) ≤ B+2 by omega) (Int.le_of_lt hw)
  rw [Int.two_mul] at h
  refine ⟨C.toNat,fun v x y far => ?_⟩
  rw [Int.toNat_of_nonneg (show 0 ≤ C by unfold C; omega),Int.neg_mul] at far
  have large : ((B:Int)*(v.length+1)+2)*w.s.w ≤ C*(v.length+1) := by
    apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_right
      (show ((B:Int)+2)*w.s.w ≤ C by unfold C; omega) (by omega))
    rw [Int.mul_right_comm _ w.s.w, Int.add_mul (B:Int) 2]
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt hw)
    omega
  by_cases hy : y < lo ∨ hi < y
  · exact band _ _ _ _ hy
  exact horizontal w _ _ _ _ _ (same v) (by unfold C at *; omega)

variable {r : Rule} {fixed : Prop}

theorem window {k : Nat} (h : PlanarRows.Both r k fixed) (hk : k ≤ 12) : Both fixed r := by
  obtain ⟨w,t,l,three,pos,bound,out,obs⟩ := h
  refine ⟨.window w,t,l,three,pos,Nat.le_trans bound hk,fun M i => ?_⟩
  obtain ⟨f,space,B,ok⟩ := Compact.Alignment.printed M i
  exact ⟨f,space,⟨B,fun v => (ok v).1⟩,
    fun hf => changes w (out hf) (fun v => (Words.restore (unpack (f v))).read) B
      (fun v => (ok v).2.2),fun v => obs _ _ (ok v).2.1⟩

theorem window_filled {k : Nat}
    (h : PlanarRows.Filled Compact.Detector.Unrestricted.word r k fixed) : FilledAt k fixed r := by
  obtain ⟨w,t,l,three,pos,bound,out,⟨N,H,hN,sq⟩,obs⟩ := h
  refine ⟨.window w,t,l,N,H,three,pos,bound,hN,fun M i => ?_⟩
  obtain ⟨f,space,B,ok⟩ := Compact.Alignment.printed_display M i
  refine ⟨f,space,⟨B,fun v => (ok v).1⟩,
    fun hf => changes w (out hf) (fun v => (Words.restore (unpack (f v))).read) B
      (fun v => (ok v).2.2.2),fun v => ?_⟩
  obtain ⟨grid,sparse⟩ := obs _ _ (ok v).2.1
  exact ⟨grid,sparse,sq _ _ (ok v).2.1.sparse (ok v).2.2.1⟩

theorem intrinsic_filled (h : IntrinsicallyUniversal r.ca) : FilledAt 4 fixed r := by
  obtain ⟨w,D,i,j,g,ψ,a,b,H,hw,hd,hg,_,_,_,_,obs⟩ :=
    FourCells.four_filled h (FourCells.vertical_radius r.ca)
  let t := FourCells.grid w i j g hg a b
  let d := Decoder.blocks w hw (fun c x y => ψ c x.val y.val)
  refine ⟨d,t,FourCells.stamps D a b,3*D+1,H,FourCells.grid_three hw i j g hg a b,
    by simp [FourCells.stamps],by simp [FourCells.stamps],by omega,fun {n} M i => ?_⟩
  obtain ⟨f,space,len,read⟩ := FourCells.printed M i
  have e : d.plane ∘ f = fun v => enc w ψ (seed blank (start ⟨n,M,i,inputTape v⟩)) := by
    funext v
    simp only [Function.comp_apply,d,Decoder.plane,read]
    rfl
  refine ⟨f,space,len,fun _ => ?_,fun v => ?_⟩
  · rw [e]
    exact FourCells.input_exterior hw ψ M i
  · rw [show d.plane (f v) = _ from congrFun e v]
    obtain ⟨grid,sparse,square⟩ := obs ⟨n,M,i,inputTape v⟩
    exact ⟨grid.trans (FourCells.grid_iff r _ _ _ _ hg a b _).symm,sparse,square⟩

theorem FilledAt.weaken {q : Prop} {k : Nat} (h : FilledAt k fixed r) (imp : q → fixed) :
    FilledAt k q r := by
  obtain ⟨d,t,l,N,H,three,pos,bound,hN,p⟩ := h
  refine ⟨d,t,l,N,H,three,pos,bound,hN,fun M i => ?_⟩
  obtain ⟨f,space,len,out,obs⟩ := p M i
  exact ⟨f,space,len,fun hq => out (imp hq),obs⟩

/-- The size in the census is the length of the list on the common start. -/
theorem pair_size {n : Nat} (hn : n ∈ allRules) :
    ∃ k, (n,k) ∈ ObserverCounts.sizes ∧
      FilledAt k (n ∈ Counts.bandStarts) (Rule.ofNat n) ∧
      FilledAt k (n ∈ Counts.bandStarts) (Rule.ofNat n).exch := by
  simp only [allRules,List.mem_append] at hn
  rcases hn with (h | h) | h
  · obtain ⟨a,b⟩ := thirteen_universal_classes n h
    exact ⟨4,List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨n,h,rfl⟩)),
      intrinsic_filled a,intrinsic_filled b⟩
  · obtain ⟨k,mem,a,b⟩ := PlanarRows.direct_filled _ Compact.Alignment.valid h
    exact ⟨k,List.mem_append_left _ (List.mem_append_right _ mem),window_filled a,window_filled b⟩
  · obtain ⟨a,b⟩ := PlanarRows.circuits_filled _ Compact.Alignment.valid h
    exact ⟨CircuitOccurrence.probeBudget n,List.mem_append_right _ (List.mem_map.mpr ⟨n,h,rfl⟩),
      (window_filled a).weaken (fun _ => trivial),(window_filled b).weaken (fun _ => trivial)⟩

theorem pair_exact {n k : Nat} (mem : (n,k) ∈ ObserverCounts.sizes) :
    FilledAt k (n ∈ Counts.bandStarts) (Rule.ofNat n) ∧
    FilledAt k (n ∈ Counts.bandStarts) (Rule.ofNat n).exch := by
  obtain ⟨i,hi,both⟩ := pair_size (ObserverCounts.mem mem).1
  exact ObserverCounts.single hi mem ▸ both

theorem Filled.weaken {q : Prop} (h : Filled fixed r) (imp : q → fixed) : Filled q r := by
  obtain ⟨k,le,obs⟩ := h
  exact ⟨k,le,obs.weaken imp⟩

/-- Keep the exterior obligation on the same witnesses as all three tests. -/
theorem pair_filled {n : Nat} (hn : n ∈ allRules) :
    Filled (n ∈ Counts.bandStarts) (Rule.ofNat n) ∧
    Filled (n ∈ Counts.bandStarts) (Rule.ofNat n).exch := by
  obtain ⟨k,mem,a,b⟩ := pair_size hn
  have le := (ObserverCounts.mem mem).2.2
  exact ⟨⟨k,le,a⟩,⟨k,le,b⟩⟩

theorem filled_bound : BoundFor (Filled False) allRules 335 650 := by
  apply BoundFor.all
  intro n hn
  obtain ⟨a,b⟩ := pair_filled hn
  exact ⟨a.weaken False.elim,b.weaken False.elim⟩

theorem filled_finite_bound : BoundFor (Filled True) Counts.bandStarts 82 152 := by
  obtain ⟨_,_,_,len,num,nodup,unique,subset,_⟩ := Counts.band_count
  apply BoundFor.sublist subset ⟨len,nodup,num,unique⟩
  intro n hn
  obtain ⟨a,b⟩ := pair_filled (subset n hn)
  exact ⟨a.weaken (fun _ => hn),b.weaken (fun _ => hn)⟩

theorem Filled.both (h : Filled fixed r) : Both fixed r := by
  obtain ⟨_,_,d,t,l,_,_,three,pos,bound,_,p⟩ := h
  refine ⟨d,t,l,three,pos,by omega,fun M i => ?_⟩
  obtain ⟨f,space,len,out,obs⟩ := p M i
  exact ⟨f,space,len,out,fun v => ⟨(obs v).1,(obs v).2.1⟩⟩

theorem intrinsic (h : IntrinsicallyUniversal r.ca) : Both fixed r :=
  Filled.both ⟨4,by decide,intrinsic_filled h⟩

theorem Both.weaken {q : Prop} (h : Both fixed r) (imp : q → fixed) : Both q r := by
  obtain ⟨d,t,l,three,pos,bound,p⟩ := h
  refine ⟨d,t,l,three,pos,bound,fun M i => ?_⟩
  obtain ⟨f,space,len,out,obs⟩ := p M i
  exact ⟨f,space,len,fun hq => out (imp hq),obs⟩

/-- Keep the exterior obligation on the same witnesses as the two tests. -/
theorem pair {n : Nat} (hn : n ∈ allRules) :
    Both (n ∈ Counts.bandStarts) (Rule.ofNat n) ∧ Both (n ∈ Counts.bandStarts) (Rule.ofNat n).exch := by
  obtain ⟨a,b⟩ := pair_filled hn
  exact ⟨a.both,b.both⟩

theorem bound : BoundFor (Both False) allRules 335 650 := by
  apply BoundFor.all
  intro n hn
  obtain ⟨a,b⟩ := pair hn
  exact ⟨a.weaken False.elim,b.weaken False.elim⟩

theorem finite_bound : BoundFor (Both True) Counts.bandStarts 82 152 := by
  obtain ⟨_,_,_,len,num,nodup,unique,subset,_⟩ := Counts.band_count
  apply BoundFor.sublist subset ⟨len,nodup,num,unique⟩
  intro n hn
  obtain ⟨a,b⟩ := pair (subset n hn)
  exact ⟨a.weaken (fun _ => hn),b.weaken (fun _ => hn)⟩

end CA.Weak.Planar
