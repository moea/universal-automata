import GateAssembly
import HPocket

/-! A route reserves just one short part of the period outside its
private delay boxes. No enumeration of wire intersections is needed.
Time is in pairs of physical ticks. -/
namespace CA.Trunk
open Gate Gate.Assembly
def pitch : Nat := 2^160
def period : Nat := 65536*pitch
def count : Nat := 2^88
def side : Nat := 2^132

structure Route where
  id : Nat
  phase : Nat
  cost : Nat
  front : Nat
  rear : Nat
  deriving Repr

def Route.good (a : Route) : Bool :=
  decide (a.phase < 65536 ∧ 10*a.cost < pitch ∧
    511+316*count ≤ a.front ∧ a.front ≤ 2*period ∧
    511+316*count ≤ a.rear ∧ a.rear ≤ 2*period)
def ok (prev : Nat) : List Route → Bool
  | [] => true
  | a::as => a.good && decide (prev≤a.phase) && ok (a.phase+1) as

def Before (a b : Route) := a.phase<b.phase
def On (a : Route) (t : Int) : Prop :=
  ∃ q : Int, let t0 := q*(period:Int)+a.phase*(pitch:Int)
             t0 ≤ t ∧ t ≤ t0+a.cost

theorem ordered (xs : List Route) (p : Nat) (h : ok p xs = true) :
    (∀ a ∈ xs, a.good = true ∧ p ≤ a.phase) ∧ xs.Pairwise Before := by
  induction xs generalizing p with
  | nil => simp
  | cons a xs ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨valid,ordered⟩ := ih (a.phase+1) h.2
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,ordered⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|tail
      · exact h.1
      have := valid x tail
      exact ⟨this.1,by omega⟩
    · intro b hb; exact (valid b hb).2

theorem gap (a b : Route) (ga : a.good=true) (gb : b.good=true)
    (ne : a.phase ≠ b.phase) (u v : Int) (hu : On a u) (hv : On b v) :
    u+20 ≤ v ∨ v+20 ≤ u := by
  rcases hu with ⟨i,hu⟩
  rcases hv with ⟨j,hv⟩
  simp only [Route.good,decide_eq_true_eq] at ga gb
  have ha := ga.1
  have hb := gb.1
  have sa := ga.2.1
  have sb := gb.2.1
  clear ga gb
  simp only [period,pitch,Int.natCast_mul,Int.natCast_pow] at hu hv sa sb
  by_cases h : i=j
  · subst j; omega
  by_cases k : i<j <;> omega

theorem crossing (a b : Route) (ga : a.good=true) (gb : b.good=true)
    (ne : a.phase ≠ b.phase) (u v : Int) (hu : On a u) (hv : On b v)
    (r : Nat) (hr : r ∈ [453,461]) (p q : Point) (m n : Frame)
    (x y origin : Int) (hm : m.horizontal=true) (hn : n.horizontal=false)
    (hp : crossingAt p m x y (u-origin)) (hq : crossingAt q n x y (v-origin))
    (T : Nat) : run r (2*T) (draw (pose p m H ++ pose q n H)) =
      draw (along p m H T ++ along q n H T) := by
  have d := gap a b ga gb ne u v hu hv
  exact timed_cross r hr p q m n H H (.inl rfl) (.inl rfl)
    x y _ _ hm hn hp hq (by omega) T

/-- Any number of arbitrary simultaneously crossing shapes are harmless
if each is absent outside the assigned shared segment of its journey. -/
theorem all_at_once (r : Nat) (hr : r ∈ [453,461]) (xs : List Route)
    (pass : ok 0 xs=true) (t : Int) (cloud : Route → Scene)
    (active : ∀ a ∈ xs, ∀ x y, cloud a x y=true → On a t) :
    run r 2 (cover (xs.map cloud)) = cover (xs.map (fun a => run r 2 (cloud a))) := by
  obtain ⟨valid,order⟩ := ordered xs 0 pass
  have h : (xs.map cloud).Pairwise (SeparateAt 4) := by
    rw [List.pairwise_map]
    refine order.imp_of_mem ?_
    intro a b ha hb before
    intro x y hx w z hz
    have d := gap a b (valid _ ha).1 (valid _ hb).1 (Nat.ne_of_lt before)
      t t (active a ha x y hx) (active b hb w z hz)
    omega
  rw [many 2 _ (light2 r) (diagonal_blank _ hr) _ h,List.map_map]
  rfl

end CA.Trunk

namespace CA.Trunk
open HRoute

/-- Emit k exact copies of the same physical dogleg description. -/
def copies (r : Int) : Nat → Path
  | 0 => []
  | n+1 => block r ++ copies r n

theorem copies_bank (r B : Int) (lo : 128≤r) (hi : r≤B) (k : Nat)
    {tail : Path} {n : Nat} {d : Int} (h : Bank B n tail d) :
    Bank B (k+n) (copies r k++tail) (k*r+d) := by
  induction k with
  | zero => simpa [copies] using h
  | succ k ih =>
    rw [copies,List.append_assoc,Nat.succ_add,Int.natCast_succ,Int.add_mul,Int.one_mul,
        show (k:Int)*r+r+d=r+(k*r+d) by omega]
    exact Bank.cons r lo hi ih

def halves (D : Int) := (D-parity D-60*(count:Int))/2
def base (D : Int) := halves D / (count:Int)
def extra (D : Int) := (halves D % (count:Int)).toNat
def twoRuns (D : Int) : Path :=
  copies (base D+1) (extra D) ++ copies (base D) (count-extra D)

theorem runs_bank (D : Int) (lo : 511+316*(count:Int) ≤ D) (hi : D ≤ 2*(period:Int)) :
    Bank (2*count) count (twoRuns D) (halves D) := by
  have f : 128 ≤ base D ∧ base D+1 ≤ 2*(count:Int) ∧ extra D ≤ count := by
    unfold base extra halves parity count
    unfold count at lo
    unfold period pitch at hi
    split <;> omega
  have total : ((extra D):Int)*(base D+1) + ((count-extra D : Nat):Int)*base D = halves D := by
    rw [Int.mul_add,Int.mul_one,Int.natCast_sub f.2.2,Int.sub_mul]
    have b : (extra D : Int) + (count:Int)*base D = halves D := by
      unfold extra base
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold count; decide))]
      unfold count; omega
    omega
  have g := copies_bank (base D) (2*count) f.1 (by omega) (count-extra D)
    (Bank.nil (bound:=2*count))
  rw [Nat.add_zero,List.append_nil,Int.add_zero] at g
  have h := copies_bank (base D+1) _ (by omega) f.2.1 (extra D) g
  rw [Nat.add_sub_of_le f.2.2,total] at h
  exact h

def packed (D : Int) := delay 453 512 0 (parity D) ++ twoRuns D

theorem packed_run (D : Int) (lo : 511+316*(count:Int) ≤ D) (hi : D ≤ 2*(period:Int)) :
    Valid 453 false (packed D) ∧
    HRoute.run initial (packed D) =
      ⟨512*((count:Int)+1),0,512*((count:Int)+1)+D,.E,.N⟩ := by
  have h := runs_bank D lo hi
  have fit : Fits 453 512 0 (parity D) := by
    unfold parity
    split <;> constructor <;> intros <;> omega
  have eq : D=parity D+60*(count:Int)+2*halves D := by
    unfold halves parity; split <;> omega
  refine ⟨valid_append (delay_valid fit) (bank_valid 453 h),?_⟩
  rw [packed,run_append,delay_result fit,run_from,bank_total h]
  simp [translate]; omega

#print axioms crossing
#print axioms all_at_once
#print axioms runs_bank
#print axioms packed_run
end CA.Trunk
