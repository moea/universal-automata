import Scan
import OneLine

/-! Put a clock at 0 and move the serialized three-field writes from
q to 2q+7. The data step is inherited from Scan.lean.
This proves an isolated physical port with a fixed 126-slot lag. -/
namespace CA.Together
open CA.Diagonal.Pair

def clockPhase (q : Nat) : Prop := q%12 = 4 ∨ q%12 = 8

theorem spacing {q : Nat} (h : Power q) :
    q = 1 ∨ q = 2 ∨ q%12=4 ∨ q%12=8 := by
  by_cases t : 4 ≤ q
  · exact .inr (.inr (OneLine.phase h t))
  obtain ⟨a,rfl⟩ := h
  match a with
  | 0 | 1 => decide
  | k+2 =>
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k+2 by omega)
    omega


open CA.Echo CA.Echo.Port CA.Diagonal.Pair CA.Diagonal.Pair.Echo
open OnePort Three

def atSlot (q : Nat) := 2*q+7
def stored (W : Stream) (q : Nat) :=
  if q=0 then true else if q%2=1 ∧ 7≤q then W ((q-7)/2) else false
def query (q : Nat) := decide (q%12=3 ∨ q%12=4 ∨ q%12=5 ∨ q%12=8)

theorem positions (W : Stream) {q : Nat} (hit : stored W q = true) :
    q=0 ∨ ∃ j, q=atSlot j ∧ W j = true := by
  unfold stored at hit
  split at hit
  · exact .inl (by assumption)
  · split at hit
    · exact .inr ⟨_,by unfold atSlot; omega,hit⟩
    · contradiction

theorem dyadic (q : Nat) : Power (2*q) ↔ Power q := by
  constructor
  · rintro ⟨(_|n),h⟩
    · simp only [Nat.pow_zero] at h; omega
    · rw [Nat.pow_succ] at h; exact ⟨n,by omega⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,by rw [Nat.pow_succ]; omega⟩

theorem mapped (W : Stream) (q : Nat) :
    history (stored W) (atSlot q) = (history W q).map atSlot ++ [0] := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have on : stored W (atSlot q) = W q := by
      unfold stored atSlot
      rw [if_neg (by omega),if_pos (by omega),show (2*q+7-7)/2=q by omega]
    have off : stored W (atSlot q+1) = false := by
      unfold stored atSlot
      rw [if_neg (by omega),if_neg (by omega)]
    rw [show atSlot (q+1)=atSlot q+1+1 by unfold atSlot; omega,
        history,off,if_neg (by decide),history,on,ih,history]
    cases W q <;> simp

theorem scaled (l : List Nat) (q : Nat) :
    echo (l.map atSlot ++ [0]) (atSlot q) = echo l q := by
  induction l with
  | nil =>
    change (tap (atSlot q) 0 ^^ false) = false
    have z : tap (atSlot q) 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := spacing ((tap_spec _ _).mp h).2
      unfold atSlot at this
      omega
    rw [z]; rfl
  | cons x xs ih =>
    have e : tap (atSlot q) (atSlot x) = tap q x := by
      apply Bool.eq_iff_iff.mpr
      rw [tap_spec,tap_spec,show atSlot q-atSlot x=2*(q-x) by unfold atSlot; omega,dyadic]
      exact and_congr (by unfold atSlot; omega) Iff.rfl
    rw [List.map_cons,List.cons_append]
    change (tap (atSlot q) (atSlot x) ^^ echo _ _) = (tap q x ^^ echo xs q)
    rw [e,ih]

variable {m b : Nat} (big : 8*(126+24*b)+1 ≤ 2^m) (even : m%2=0)
  {W : Stream} (sw : Scheduled3 m b W)
include big even sw

theorem phaseWrite {j : Nat} (e : W j = true) :
    atSlot j % 12 = 9 ∨ atSlot j % 12 = 11 := by
  obtain ⟨n,i,k,_,_,rfl⟩ := sw _ e
  have := residue big even n (3*i+k)
  unfold atSlot
  split at this <;> omega

theorem safe : AllowedGap (stored W) query := by
  refine ⟨rfl, fun q h => ?_⟩
  rcases positions W h with rfl|⟨j,rfl,w⟩
  · exact ⟨rfl,fun _ l => by omega⟩
  have := phaseWrite big even sw w
  refine ⟨decide_eq_false (by omega),?_⟩
  intro k lt hit bad
  rcases positions W hit with rfl|⟨i,rfl,v⟩
  · have z := spacing bad
    unfold atSlot at *
    omega
  rw [show atSlot j-atSlot i=2*(j-i) by unfold atSlot; omega,dyadic] at bad
  exact (admissible big even (widen sw) Three.phase).2 j w |>.2 i
    (by unfold atSlot at lt; omega) v bad

variable (r : Nat) (hr : r ∈ [453,461])
include hr

theorem clock {q : Nat} (h : clockPhase q) :
    result r 176 0 (stored W) query q = false ↔ Power q := by
  unfold clockPhase at h
  have aux (k : Nat) (pos : 0 < k) : echo (history (stored W) k) q = tap q 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases z : k=0
      · subst k
        change (tap q 0 ^^ false) = _
        simp
      rw [history]
      split
      · rename_i on
        have no : tap q k = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          obtain ⟨j,rfl,e⟩ := (positions W on).resolve_left z
          have := phaseWrite big even sw e
          obtain ⟨lt,d⟩ := (tap_spec _ _).mp hit
          have p := spacing d
          omega
        change (tap q k ^^ echo _ q) = _
        rw [no,ih (by omega)]
        simp
      · exact ih (by omega)
  have on : query q = true := decide_eq_true (by omega)
  rw [sampledGap r hr 176 (by decide) (by decide) _ _ (safe big even sw)
       0 (by decide) (by decide) (by decide) _ (by omega),reply,on,Bool.true_and,aux _ (by omega)]
  simp [tap_spec, show 0<q by omega]

theorem recover {q : Nat} (on : poll q = true) :
    result r 176 0 (stored W) query (atSlot q) = result r 176 0 W poll q := by
  have := Three.phase q on
  have h : query (atSlot q) = true := decide_eq_true (by unfold atSlot; omega)
  rw [sampledGap r hr 176 (by decide) (by decide) _ _ (safe big even sw)
       0 (by decide) (by decide) (by decide) _ (by unfold atSlot; omega),
      sampledGap r hr 176 (by decide) (by decide) _ _ (admissible big even (widen sw) Three.phase)
       0 (by decide) (by decide) (by decide) _ (by omega),reply,reply,on,h,mapped,scaled]

theorem prefixQuiet (n q : Nat) (s : sample (start m n) q) (early : q < probe m n 0 0) :
    result r 176 0 (stored W) query (atSlot q) = true := by
  rw [recover big even sw r hr (probes s), quietPrefix big even sw r hr n q s early]

theorem data (n i j : Nat) (hi : i < b+2*n) (hj : j<3) :
    result r 176 0 (stored W) query (atSlot (probe m n i j)) = !(W (field m n i j)) := by
  rw [recover big even sw r hr (phaseOn big even _ _ _ (by omega)),dataScan big even sw r hr _ _ _ hi hj]

theorem blank (n : Nat) (pos : 0<b) :
    result r 176 0 (stored W) query (atSlot (probe m n (b+2*n) 0)) = true := by
  rw [recover big even sw r hr (phaseOn big even _ _ _ (by omega)),blankScan big even sw r hr _ pos]

omit big even sw hr in
theorem timing (n i j : Nat) :
    atSlot (field m n (i+1) j) = atSlot (field m n i j)+36 ∧
    atSlot (field m (n+1) i j) = atSlot (probe m n i j)+126 := by
  have := cadence m n i j
  unfold atSlot
  omega

#print axioms clock
#print axioms prefixQuiet
#print axioms data
#print axioms blank
#print axioms timing
end CA.Together
