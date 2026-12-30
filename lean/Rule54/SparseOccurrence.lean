import PlanarGrid
import SparseCheck
import Unrestricted
import WindowStamp

/-! Transfer unrestricted pattern occurrence using a checked sparse list.
The same argument treats vertically periodic and single-band starts. -/
namespace CA.Weak.Occurrence.Sparse
open Detector Detector.Unrestricted Strip54 Rule54Lean

private theorem mask : ∀ q ∈ Short.probes, q.2 = bit q.1 := by decide +kernel

private theorem extent : ∀ i ∈ available, lo ≤ i ∧ i ≤ hi := by decide +kernel

/-- Relate the finite certificate data to the reference word without
evaluating the interval between the observed positions. -/
theorem word_bit (i : Int) (hi : i ∈ available) : Unrestricted.word i = bit i := by
  rcases List.mem_append.mp hi with h|h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact (Short.supported q hq).trans (mask q hq)
  have e := front_bits
  simp only [Prod.mk.injEq] at e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2

/-- The eight mandatory sites in the row premise are exactly the
unrestricted source test used by the circuit transfer. -/
theorem shortReady {a : Rule54.Row} {P : Prop} (h : PlanarSource.Ready a P) :
    P ↔ ∃ k z, Short.Hit (Rule54.steps k a) z := by
  constructor
  · intro e
    obtain ⟨t,X,ok⟩ := h.1 e
    refine ⟨4*t,4*X,Short.hit_iff.mpr (fun q hq => ?_)⟩
    exact (ok q.1 (List.mem_append_left _ (List.mem_map_of_mem hq))).trans (mask q hq).symm
  · rintro ⟨k,z,hit⟩
    apply h.2
    refine ⟨k,z,fun i hi => ?_⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (Short.hit_iff.mp hit q hq).trans (mask q hq)

variable {v : View} {cut : Option Int} {r : Rule} {E : Bool → Rule54.Row → Config Bool}
  {ps : List Probe}

/-- Outside the overlap interval, both upper and lower exterior shifts
have the same effect as one disjoint positive shift with the same residue. -/
private theorem vertical (m : Models v cut r E) (Y : Int) :
    ∃ y ∈ shifts v cut, Y % v.h = y % v.h ∧
      ∀ k, inside v cut k → (inside v cut (Y+k) ↔ inside v cut (y+k)) := by
  have hh := m.height
  have hp : 0 < (v.h : Int) := by omega
  have lo := Int.emod_nonneg Y (by omega : (v.h : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos Y hp
  cases cut with
  | none =>
    obtain ⟨a,e⟩ := View.reduce Y hh
    refine ⟨Y%v.h, List.mem_map.mpr ⟨_,a,e⟩, (Int.emod_emod _ _).symm, ?_⟩
    intro k _; rfl
  | some c =>
    have mem (y : Int) (l : 1-(v.h : Int) ≤ y) (h : y < 2*(v.h : Int)) :
        y ∈ shifts v (some c) := by
      refine List.mem_map.mpr ⟨(y+v.h-1).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega
    by_cases active : 1-(v.h : Int) ≤ Y ∧ Y < v.h
    · exact ⟨Y,mem _ active.1 (by omega),rfl,fun _ _ => Iff.rfl⟩
    refine ⟨Y%v.h+v.h,mem _ (by omega) (by omega),?_,?_⟩
    · rw [Int.add_emod_right,Int.emod_emod]
    intro k hk
    simp only [inside] at hk ⊢
    omega

private theorem sameSample (m : Models v cut r E) (p u) {x y x' y' : Int}
    (hx : x%v.w = x'%v.w) (hy : y%v.h = y'%v.h)
    (he : inside v cut y ↔ inside v cut y') (l a b j) :
    sample v cut p u x y l a b j = sample v cut p u x' y' l a b j := by
  have cell (l a b) : v.cell p u x y l a b j = v.cell p u x' y' l a b j := by
    rw [← m.period p u x y, hx, hy, m.period]
  cases cut with
  | none => exact cell l a b
  | some c =>
    simp only [inside] at he
    simp only [sample,he,cell]

private theorem forward (m : Models v cut r E) (h : valid v cut ps)
    (a : Rule54.Row) (t : Nat) (X : Int)
    (e : ∀ i ∈ available, Rule54.steps (4*t) a (4*X+i) = bit i) :
    ∃ (k : Nat) (U Y : Int), ∀ p ∈ ps.map (physical v),
      iter r.ca.step k (E false a) (U+p.1) (Y+p.2.1) = p.2.2 := by
  refine ⟨v.g*(4*t),v.g*(4*X),0,?_⟩
  rw [List.forall_mem_map]
  intro q hq
  obtain ⟨hj,_,hi,yes⟩ := h.2.1 q hq
  let row := Rule54.steps (4*t) a
  change iter r.ca.step _ _ (v.g*(4*X)+(v.g*q.i+q.j)) (0+q.y) = q.b
  rw [View.rounds_of_advance (v:=v) (r:=r) m.advance,show ((4*t)%2 == 1) = false by simp; omega,
      ← Int.add_assoc, ← Int.mul_add, Int.zero_add]
  have read := m.read false row 0 0 q.j m.width m.width hj (4*X+q.i) q.y
  simp only [iter, Nat.zero_add, Int.add_assoc, Int.add_sub_assoc] at read
  rw [read]
  have hd : (v.w : Int) ∣ 4*X := by
    obtain ⟨n,hn⟩ := m.divides
    exact ⟨n*X,by rw [hn,Int.mul_assoc]⟩
  have hx : (4*X+q.i)%v.w = q.i%v.w := by
    rw [Int.add_emod,Int.emod_eq_zero_of_dvd hd,Int.zero_add,Int.emod_emod]
  have eq : row (4*X+q.i) = bit q.i := e _ hi
  rw [sameSample m false 0 hx rfl Iff.rfl,eq]
  exact yes _ _ (e _) (e _)

/-- Every physical occurrence gives a common alignment and a compatible
triple at every source offset. The overlap at 4 and 5 is forced. -/
private theorem backward (m : Models v cut r E) (h : valid v cut ps)
    (a : Rule54.Row) (T : Nat) (U Y : Int)
    (hit : ∀ p ∈ ps.map (physical v), iter r.ca.step T (E false a) (U+p.1) (Y+p.2.1) = p.2.2) :
    ∃ (t : Nat) (X : Int), ∀ i ∈ required, Rule54.steps t a (X+i) = bit i := by
  let t := T / v.g
  let u := T % v.g
  let X := U / v.g
  let d := (U % v.g).toNat
  let x := (X % v.w).toNat
  let p := (t%2 == 1)
  let row := Rule54.steps t a
  have ht : T = v.g*t+u := (Nat.div_add_mod T v.g).symm
  have hu : u < v.g := Nat.mod_lt _ m.width
  obtain ⟨hd,ed⟩ := View.reduce U m.width
  obtain ⟨hx,ex⟩ := View.reduce X m.horizontal
  obtain ⟨y,hy,ey,levels⟩ := vertical m Y
  have eU : U = v.g*X+d := by
    unfold d X
    rw [ed,Int.ediv_add_emod]
  have matched (i : Int) : fits v cut ps p u d x y i
      (row (X+i-1)) (row (X+i)) (row (X+i+1)) := by
    intro q hq
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hq
    have hitq := hit _ (List.mem_map_of_mem mem)
    have eqi : q.i = i := beq_iff_eq.mp eq
    obtain ⟨hj,insideq,_⟩ := h.2.1 q mem
    change iter r.ca.step T _ (U+(v.g*q.i+q.j)) (Y+q.y) = q.b at hitq
    rw [ht,iter_add,View.rounds_of_advance (v:=v) (r:=r) m.advance,eU,eqi,
        show (v.g:Int)*X+d+(v.g*i+q.j) = v.g*(X+i)+↑(d+q.j) by
          rw [Int.mul_add,Int.natCast_add]; omega,
        m.read _ _ _ _ _ hu (List.mem_range.mp hd) hj] at hitq
    refine (sameSample m p u ?_ ?_ (levels _ insideq).symm _ _ _ _).trans hitq
    · unfold x; rw [ex,Int.emod_add_emod]
    · rw [Int.add_emod y, Int.add_emod Y, ey]
  have four := matched 4
  have five := matched 5
  rw [show X+4+1 = X+5 by omega] at four
  rw [show X+5-1 = X+4 by omega] at five
  have checked := h.2.2 p u (List.mem_range.mpr hu) d hd x hx y hy
    ⟨_,_,⟨_,four⟩,⟨_,five⟩⟩
  rcases checked.resolve_right (fun bad => bad (fun i _ => ⟨_,_,_,matched i⟩)) with middle | right
  · refine ⟨t,X,?_⟩
    intro i hi
    change row (X+i) = bit i
    apply Decidable.byContradiction
    intro neq
    have z := matched i
    rw [Bool.eq_not_of_ne neq] at z
    exact middle i hi _ _ z
  · refine ⟨t,X+1,?_⟩
    intro i hi
    rw [show X+1+i = X+i+1 by omega]
    change row (X+i+1) = bit i
    apply Decidable.byContradiction
    intro neq
    have z := matched i
    rw [Bool.eq_not_of_ne neq] at z
    exact right i hi _ _ z

/-- Track the exact witness length as well as its upper bound. -/
def ReadsAt (r : Rule) (f : Rule54.Row → Config Bool) (k : Nat) : Prop :=
  ∃ l : List (Int × Int × Bool), l.length = k ∧ (l.map fun p => (p.1,p.2.1)).Nodup ∧ ∀ z : Instance,
    z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ l,
      iter r.ca.step t (f (queueWords (input z.machine (z.state,z.tape))).read)
        (X+p.1) (Y+p.2.1) = p.2.2

theorem ReadsAt.bounded {f : Rule54.Row → Config Bool} {k : Nat}
    (obs : ReadsAt r f k) (hk : k ≤ 11) : Reads r f := by
  obtain ⟨l,rfl,_,h⟩ := obs
  exact ⟨l,hk,h⟩

/-- The geometric proof uses only the two implications about the row.
The list and its exact length are independent of both row and source. -/
def RowReadsAt (r : Rule) (f : Rule54.Row → Config Bool) (k : Nat) : Prop :=
  ∃ l : List (Int × Int × Bool), l.length = k ∧ (l.map fun p => (p.1,p.2.1)).Nodup ∧
    ∀ a P, PlanarSource.Ready a P → (P ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ l,
      iter r.ca.step t (f a) (X+p.1) (Y+p.2.1) = p.2.2)

theorem rowTransfer (m : Models v cut r E) (h : valid v cut ps) :
    RowReadsAt r (E false) ps.length := by
  refine ⟨ps.map (physical v),List.length_map _,h.1.2,fun a P H => ?_⟩
  constructor
  · intro e
    obtain ⟨t,X,ok⟩ := H.1 e
    exact forward m h a t X ok
  · rintro ⟨T,U,Y,hit⟩
    exact H.2 (backward m h a T U Y hit)

/-- Instantiation for the original queue compiler. -/
private theorem queueReady (z : Instance) :
    PlanarSource.Ready (queueWords (input z.machine (z.state,z.tape))).read z.halts := by
  rw [queue_read]
  have geo := full_geometry z.machine (z.state,z.tape)
  have e := halting_iff z.machine (z.state,z.tape)
  constructor
  · intro stops
    obtain ⟨t,X,ok⟩ := complete geo (e.mp stops)
    refine ⟨t,X,fun i hi => ?_⟩
    obtain ⟨l,u⟩ := extent i hi
    exact (ok i (by omega) (by omega)).trans (word_bit i hi)
  · rintro ⟨t,X,ok⟩
    apply e.mpr
    apply Short.sound geo (t:=t) (X:=X)
    apply Short.hit_iff.mpr
    intro q hq
    exact (ok q.1 (List.mem_map_of_mem hq)).trans (mask q hq).symm

theorem RowReadsAt.queue {f : Rule54.Row → Config Bool} {k : Nat}
    (h : RowReadsAt r f k) : ReadsAt r f k := by
  obtain ⟨l,len,dist,obs⟩ := h
  exact ⟨l,len,dist,fun z => obs _ _ (queueReady z)⟩

theorem transferExact (m : Models v cut r E) (h : valid v cut ps) : ReadsAt r (E false) ps.length :=
  (rowTransfer m h).queue

/-- One list of at most 11 probes, independent of the input, recognises
halting at arbitrary integer positions and arbitrary physical times. -/
theorem transfer (m : Models v cut r E) (h : valid v cut ps) : Reads r (E false) :=
  (transferExact m h).bounded h.1.1

end CA.Weak.Occurrence.Sparse
