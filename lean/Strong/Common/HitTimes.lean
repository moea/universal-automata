import GateScene

/-! Consequences of a first-hit calculation shared by the two layouts.
The site list and observation time are arbitrary. Only the physical
calculation for each layout needs to know how the terminal is driven. -/
namespace CA.Gate.HitTimes

variable {r d : Nat} {s : Sites} {H : Prop}

/-- Exchange the colours of the whole trace, including the dark prefix. -/
theorem first_dual (exchange : Rule.ofNat d = (Rule.ofNat r).exch) {t : Nat}
    (first : run r t (draw s) 0 0 = true ∧
      ∀ k, k < t → run r k (draw s) 0 0 = false) :
    run d t (neg (draw s)) 0 0 = false ∧
      ∀ k, k < t → run d k (neg (draw s)) 0 0 = true := by
  simpa only [run,exchange,Rule.iter_exch,neg,Bool.not_eq_false',Bool.not_eq_true'] using first

theorem any_dual (exchange : Rule.ofNat d = (Rule.ofNat r).exch)
    (hit : H ↔ ∃ t, run r t (draw s) 0 0 = true) :
    H ↔ ∃ t, run d t (neg (draw s)) 0 0 = false := by
  simpa only [run,exchange,Rule.iter_exch,neg,Bool.not_eq_false'] using hit

/-- Forward simulation supplies the exact time. The converse only
needs soundness of the unrestricted-in-time observer. -/
theorem first_even {stops : Nat → Prop} (time : Nat → Nat)
    (compiled : H ↔ ∃ n, stops n)
    (exactTime : ∀ n, stops n → run r (time n) (draw s) 0 0 = true ∧
      ∀ k, k < time n → run r k (draw s) 0 0 = false)
    (parity : ∀ n, 2*(time n / 2) = time n)
    (hit : H ↔ ∃ t, run r t (draw s) 0 0 = true) :
    H ↔ ∃ t, run r (2*t) (draw s) 0 0 = true ∧
      ∀ j, j < 2*t → run r j (draw s) 0 0 = false := by
  constructor
  · intro h
    obtain ⟨n,stop⟩ := compiled.mp h
    refine ⟨time n / 2, ?_⟩
    rw [parity]
    exact exactTime n stop
  · rintro ⟨t,on,_⟩
    exact hit.mpr ⟨2*t,on⟩

theorem even (first : H ↔ ∃ t, run r (2*t) (draw s) 0 0 = true ∧
      ∀ j, j < 2*t → run r j (draw s) 0 0 = false)
    (hit : H ↔ ∃ t, run r t (draw s) 0 0 = true) :
    H ↔ ∃ t, run r (2*t) (draw s) 0 0 = true := by
  constructor
  · intro h
    obtain ⟨t,on,_⟩ := first.mp h
    exact ⟨t,on⟩
  · rintro ⟨t,on⟩
    exact hit.mpr ⟨2*t,on⟩

end CA.Gate.HitTimes
