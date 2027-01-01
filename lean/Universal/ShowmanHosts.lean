/-
Halting depends on the encoding in the thirteen intrinsically universal
classes of Theorem 2, for both members of every class: the same source
automaton, state and rows, which depend on the Turing machine only, have an
encoding under which one pattern on four cells detects halting and a block
simulation under which no finite set of patterns does.
-/
import TheoremA
import Universal.ShowmanPatterns
namespace CA.Showman

theorem thirteen_classes_halting (r : Nat) (hr : r ∈ allIntrinsic) {Γ Q : Type}
    (M : Machine Γ Q) (c : Coded Γ) (d : Coded Q) :
    (RowEncodingDetects M (listed c) (Rule.ofNat r).ca ∧
      SimulationHides M (listed c) (Rule.ofNat r).ca) ∧
    (RowEncodingDetects M (listed c) (Rule.ofNat r).exch.ca ∧
      SimulationHides M (listed c) (Rule.ofNat r).exch.ca) :=
  ⟨(halting_depends_on_encoding M c d).2 _ (thirteen_universal_classes r hr).1,
   (halting_depends_on_encoding M c d).2 _ (thirteen_universal_classes r hr).2⟩

#print axioms thirteen_classes_halting

end CA.Showman
