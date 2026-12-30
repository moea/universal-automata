import AlarmMachine
import IntrinsicAlarm
import TheoremA

/-! A fixed pattern at any time and translate for each intrinsically
universal rule, on a finite perturbation of a doubly periodic plane. -/
namespace CA.Weak.Alarm

variable {β : Type} {F : Automaton β}

/-- For a particular simulation of the 32 interpreter symbols and two
alarm colours, the test uses exactly the supplied costs and block code. -/
theorem periodic_at {w : Int} {g R : Nat}
    {φ : Target.Cell AlarmMachine.Cell → Int → Int → β}
    (hw : 0 < w) (hg : 0 < g) (inj : BlockInjective w φ)
    (sim : ∀ a, iter F.step g (enc w φ a) =
      enc w φ ((Target.machine AlarmMachine.update AlarmMachine.trigger).step a))
    (bound : Bounds F R) :
    SquareAt AlarmMachine.blank AlarmMachine.start F R w g
      (fun v => φ (.inl v)) (enc w φ (Target.light false)) :=
  transferSquareAt (f := AlarmMachine.update) (trigger := AlarmMachine.trigger)
    rfl rfl AlarmMachine.support AlarmMachine.stop AlarmMachine.once hw hg inj sim bound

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
  obtain ⟨a, b⟩ := thirteen_universal_classes n hn
  exact ⟨intrinsic a, intrinsic b⟩

end CA.Weak.Alarm
