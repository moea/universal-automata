/-
The transfer theorem in the thirteen intrinsically universal classes of
Theorem 2: both members of every class transfer every local event of
every one-dimensional cellular automaton on a finite alphabet, under an
encoding that depends on the event. Both also simulate Rule 54 under an
encoding that transfers neither 0101 nor 1001.
-/
import TheoremA
import Universal.Transfer
import Universal.HalfStep
namespace CA.Transfer

/-- All thirteen classes, for any source and event. -/
theorem thirteen_classes (r : Nat) (hr : r ∈ allIntrinsic) {S : Type} (code : Coded S)
    (G : Line S) (e : Event S) :
    Transfers (Rule.ofNat r).ca G e ∧ Transfers (Rule.ofNat r).exch.ca G e :=
  ⟨transfer (thirteen_universal_classes r hr).1 code G e,
   transfer (thirteen_universal_classes r hr).2 code G e⟩

/-- In particular every finite pattern of every elementary rule, such as
Rule 54 or Rule 110, whether or not both colours occur in it. -/
theorem thirteen_classes_eca (r : Nat) (hr : r ∈ allIntrinsic) (n : Nat) (l : List (Int × Bool)) :
    Transfers (Rule.ofNat r).ca (eca n) (Event.pattern l) ∧
    Transfers (Rule.ofNat r).exch.ca (eca n) (Event.pattern l) :=
  thirteen_classes r hr codedBool _ _

/-- In all 26 rules, one encoding of Rule 54 transfers 0101 and another does not. -/
theorem thirteen_classes_two_encodings (r : Nat) (hr : r ∈ allIntrinsic) :
    HalfStep.TwoEncodings (Rule.ofNat r).ca ∧ HalfStep.TwoEncodings (Rule.ofNat r).exch.ca :=
  ⟨HalfStep.two_encodings (thirteen_universal_classes r hr).1,
   HalfStep.two_encodings (thirteen_universal_classes r hr).2⟩

#print axioms thirteen_classes
#print axioms thirteen_classes_eca
#print axioms thirteen_classes_two_encodings

end CA.Transfer
