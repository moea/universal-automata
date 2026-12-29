import FiniteRepeat
import Schedule
import Engine
import SerialFeedback

/-! Limits of the packet architecture. The write bound uses the port's
    admissibility condition, including the dyadic gaps 1 and 2. A controller
    without unbounded storage has a finite state after the loader empties,
    counting finite wires, phases and bounded delays as part of that state. -/
namespace CA.MemoryLower
open Echo Echo.Port Stream15

/-- A port satisfying the general gap condition can accept at most one
    write in three consecutive slots. -/
theorem gap {W A : Stream} (ok : AllowedGap W A) {q t : Nat}
    (lt : q < t) (w : W q = true) (v : W t = true) : q+3 ≤ t := by
  have no := (ok.2 t v).2 q lt w
  have one : t-q ≠ 1 := fun h => no ⟨0,h⟩
  have two : t-q ≠ 2 := fun h => no ⟨1,h⟩
  omega

/-- Number of writes in slots a through a+n-1. -/
def count (W : Stream) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count W a n + (if W (a+n) then 1 else 0)

theorem write_bound {W A : Stream} (ok : AllowedGap W A) (a n : Nat) :
    count W a n ≤ (n+2)/3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [count]
    | 1 => simp [count]; split <;> decide
    | 2 =>
      have x := gap ok (q:=a) (t:=a+1) (by omega)
      simp only [count,Nat.add_zero]
      split <;> split <;> first | omega | have := x (by assumption) (by assumption); omega
    | n+3 =>
      have bound := ih n (by omega)
      have x := gap ok (q:=a+n) (t:=a+(n+1)) (by omega)
      have y := gap ok (q:=a+n) (t:=a+(n+2)) (by omega)
      have z := gap ok (q:=a+(n+1)) (t:=a+(n+2)) (by omega)
      rw [count,count,count]
      split <;> split <;> split <;> first
        | omega
        | have := x (by assumption) (by assumption); omega
        | have := y (by assumption) (by assumption); omega
        | have := z (by assumption) (by assumption); omega

theorem nine_stride (m n i : Nat) : slot m 6 n (i+1) = slot m 6 n i + 3 := by
  unfold slot
  omega

private theorem valid_at (xs : List Letter) (i : Nat) (lt : i < xs.length) :
    valid ((packet xs).getD i none) = true := by
  induction xs generalizing i with
  | nil => simp at lt
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using lt)

/-- The validity line of the selected bank achieves equality over every
    active word. This is a burst rate, excluding the idle time between words. -/
theorem nine_full (m n : Nat) (x : Frame) (on : Board.running x n = true) :
    let c := start m n % 3
    let W := writes m 6 x.row.length c (track valid (Board.written x))
    AllowedGap W (listens c) ∧
      count W (slot m 6 n 0) (3 * (x.row.length + 2*n)) = x.row.length + 2*n := by
  intro c W
  have safe : AllowedGap W (listens c) := (bank_ok _ _ _ _ (by decide) _).gap
  have sent (i : Nat) (lt : i < x.row.length + 2*n) : W (slot m 6 n 0 + 3*i) = true := by
    apply (writes_iff _ _ _ _ _ _).mpr
    refine ⟨n,i,lt,rfl,?_,by unfold slot; omega⟩
    apply valid_at
    rwa [Board.written,on,if_pos rfl,size_frame]
  have full (b : Nat) (le : b ≤ x.row.length + 2*n) : b ≤ count W (slot m 6 n 0) (3*b) := by
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih =>
      have := ih (by omega)
      rw [Nat.mul_succ,count,count,count,if_pos (sent b le)]
      omega
  exact ⟨safe,Nat.le_antisymm
    (by have := write_bound safe (slot m 6 n 0) (3 * (x.row.length + 2*n)); omega)
    (full _ (Nat.le_refl _))⟩

/-- No input arrives once the finite list ends. An empty slot inside
    the list can be represented by a reserved symbol of the alphabet. -/
structure Controller where
  states : Nat
  symbols : Nat
  step : Fin states → Option (Fin symbols) → Fin states
  observe : Fin states → Option (Fin symbols) → Bool

namespace Controller
variable (c : Controller)
abbrev Seed := Fin c.states × List (Fin c.symbols)
variable (s : c.Seed)

def state : Nat → Fin c.states
  | 0 => s.1
  | t+1 => c.step (state t) s.2[t]?

def output (t : Nat) := c.observe (c.state s t) s.2[t]?

/-- A repeat occurs no later than the end of the loader plus the number
    of states. Repeated states after that cut see identical inputs. -/
theorem periodic :
    ∃ a p, 0 < p ∧ a+p ≤ s.2.length + c.states ∧
      ∀ t ≥ a, c.output s (t+p) = c.output s t := by
  obtain ⟨i,j,lt,le,eq⟩ :=
    collision (n:=c.states) (fun t => (c.state s (s.2.length+t)).val)
      (fun t _ => (c.state s _).isLt)
  let a := s.2.length + i
  let p := j-i
  have after : s.2.length ≤ a := by unfold a; omega
  have repeatAt (k : Nat) : c.state s (a+k+p) = c.state s (a+k) := by
    induction k with
    | zero =>
      rw [Nat.add_zero,show a+p = s.2.length+j by unfold a p; omega]
      exact Fin.ext eq.symm
    | succ k ih =>
      rw [show a+(k+1)+p = a+k+p+1 by omega,show a+(k+1) = a+k+1 by omega,
        state,state,ih,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  refine ⟨a,p,by unfold p; omega,by unfold a p; omega,?_⟩
  intro t hi
  have h := repeatAt (t-a)
  rw [Nat.add_sub_of_le hi] at h
  rw [output,output,h,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- The finite search includes every slot of the loader and one complete
    copy of the eventual period, including any hit at time zero. -/
def check := (List.range (s.2.length + c.states)).any (c.output s)

theorem decide_hit : c.check s = true ↔ ∃ t, c.output s t = true := by
  rw [check,List.any_eq_true]
  constructor
  · rintro ⟨t,_,yes⟩
    exact ⟨t,yes⟩
  obtain ⟨a,p,pos,le,loop⟩ := c.periodic s
  rintro ⟨t,yes⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : t < s.2.length+c.states
    · exact ⟨t,List.mem_range.mpr early,yes⟩
    have eq := loop (t-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at eq
    exact ih (t-p) (by omega) (eq.symm.trans yes)

end Controller

/-- The only effectiveness hypothesis needed for diagonalization is
    that the source can run the complement of this bounded search on
    the encoded diagonal. No computability predicate on arbitrary Lean
    functions is assumed. -/
theorem no_finite_reduction (c : Controller) (encode : Nat → Nat → c.Seed)
    (halts : Nat → Nat → Prop)
    (program : ∃ p, ∀ x, halts p x ↔ c.check (encode x x) = false) :
    ¬ ∀ p x, halts p x ↔ ∃ t, c.output (encode p x) t = true := by
  obtain ⟨p,diag⟩ := program
  intro universal
  have h := (diag p).symm.trans ((universal p p).trans (c.decide_hit _).symm)
  cases e : c.check (encode p p) <;> simp [e] at h

/-- An individual infinite timing trace already forces unbounded storage
    if it has arbitrarily late pulses followed by equally long quiet gaps.
    This part needs no effectiveness assumption. -/
theorem no_clock (c : Controller) (s : c.Seed) (clock : Stream)
    (pulses : ∀ b, ∃ t, b<t ∧ clock t=true ∧ ∀ k, 0<k → k<t → clock (t+k)=false) :
    c.output s ≠ clock := by
  intro h
  obtain ⟨a,p,pos,_,loop⟩ := c.periodic s
  obtain ⟨t,late,yes,quiet⟩ := pulses (a+p)
  have eq := loop t (by omega)
  rw [h,yes,quiet p pos (by omega)] at eq
  contradiction

/-- The clock line of the parallel installation. -/
theorem nine_clock (c : Controller) (s : c.Seed) (z : Setup) :
    c.output s ≠ sense z clockWrite clockRead := by
  apply no_clock
  intro b
  have big := Nat.lt_two_pow_self (n:=b)
  refine ⟨2^b,big,(dyadic z _ (by omega)).mpr ⟨b,rfl⟩,?_⟩
  intro k pos lt
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,eq⟩ := (dyadic z _ (by omega)).mp h
  rcases Nat.lt_or_ge b j with lo|hi
  · have step := Nat.pow_le_pow_right (show 0<2 by decide) lo
    rw [Nat.pow_succ] at step
    omega
  · have := Nat.pow_le_pow_right (show 0<2 by decide) hi
    omega

/-- The command times recovered from the single shared line. -/
theorem single_clock (c : Controller) (s : c.Seed) (r m : Nat) (x : Frame)
    (big : max 114 (36*x.row.length+49)+1 ≤ 2^m) (even : m%2 = 0) (hr : r ∈ [453,461]) :
    c.output s ≠ fun q => (SerialLine.cmd r m x q).isSome := by
  apply no_clock
  intro b
  have tick := SerialLine.tick big even r hr b
  have late : b < SerialLine.edge m b := by
    rw [SerialLine.power]
    have := Nat.lt_two_pow_self (n:=m+b+2)
    omega
  refine ⟨_,late,by rw [tick.1]; rfl,?_⟩
  intro k pos lt
  rw [tick.2 k pos lt]
  rfl

#print axioms write_bound
#print axioms nine_full
#print axioms Controller.periodic
#print axioms Controller.check
#print axioms Controller.decide_hit
#print axioms no_finite_reduction
#print axioms nine_clock
#print axioms single_clock
end CA.MemoryLower
