import Universal.Rule54
import Universal.Stripe81.Assemble
import Universal.Stripe81.Certificate

/-! B03/S0V and its colour exchange each simulate both Rule 110 and Rule 54.
The two layouts differ by three live cells per repeating block. -/
namespace CA.Stripe

theorem exchange81 : Rule.ofNat 1887 = (Rule.ofNat 81).exch := by
  have bits : ∀ i : Fin 6,
      (Rule.ofNat 1887).born i = (Rule.ofNat 81).exch.born i ∧
      (Rule.ofNat 1887).surv i = (Rule.ofNat 81).exch.surv i := by decide
  exact congr (congrArg Rule.mk (funext fun i => (bits i).1)) (funext fun i => (bits i).2)

theorem rule81 : RunsRule110With (Rule.ofNat 81) 64 128 516 4 0 19 false :=
  runs (valid .r110)

theorem rule1887 : RunsRule110With (Rule.ofNat 1887) 64 128 516 4 0 19 true := by
  rw [exchange81]
  exact rule81.exch

theorem rule81_54 : RunsRule54With (Rule.ofNat 81) 64 128 516 4 0 19 false :=
  runs (valid .r54)

theorem rule1887_54 : RunsRule54With (Rule.ofNat 1887) 64 128 516 4 0 19 true := by
  rw [exchange81]
  exact rule81_54.exch

#print axioms rule81
#print axioms rule1887
#print axioms rule81_54
#print axioms rule1887_54

end CA.Stripe
