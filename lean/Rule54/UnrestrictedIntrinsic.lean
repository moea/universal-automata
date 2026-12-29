import AlarmMachine
import IntrinsicAlarm
import TheoremA

/-! A fixed pattern at any time and translate for each intrinsically
universal rule, on a finite perturbation of a doubly periodic plane. -/
namespace CA.Weak.Alarm

variable {β : Type} {F : Automaton β}

/-- Any radius bound R gives an alarm square of side 2Rg + 2w for the
block side w and time cost g obtained from the simulation. -/
theorem periodic_of_bound (h : IntrinsicallyUniversal F) {R : Nat} (bound : Bounds F R) :
    SquareRecognises AlarmMachine.blank AlarmMachine.start F R :=
  transferSquare (f := AlarmMachine.update) (trigger := AlarmMachine.trigger)
    AlarmMachine.coded rfl rfl AlarmMachine.support AlarmMachine.stop AlarmMachine.once h bound

/-- The fixed-pattern reduction holds for every intrinsically universal
host, with no restriction on the shape of its finite neighbourhood. -/
theorem periodic (h : IntrinsicallyUniversal F) :
    SquareRecognises AlarmMachine.blank AlarmMachine.start F (Route.radius F.nbhd) :=
  periodic_of_bound h (radius_bound F)

theorem intrinsic {r : Rule} (h : IntrinsicallyUniversal r.ca) :
    Recognises AlarmMachine.blank AlarmMachine.start r :=
  (periodic h).binary

/-- All thirteen representatives and both members of each exchange pair. -/
theorem catalogue {n : Nat} (hn : n ∈ allIntrinsic) :
    Recognises AlarmMachine.blank AlarmMachine.start (Rule.ofNat n) ∧
    Recognises AlarmMachine.blank AlarmMachine.start (Rule.ofNat n).exch := by
  obtain ⟨a, b⟩ := theorem_A_all n hn
  exact ⟨intrinsic a, intrinsic b⟩

end CA.Weak.Alarm
