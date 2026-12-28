import GateLogic
/-! Six observations of H after two ticks characterize both hosts
among all 4096 binary isotropic rules in the paper's numbering. -/
namespace CA.Gate.Flight

-- Evaluate the second tick from the first-tick class numbers at the
-- centre, north, east, south and west, respectively.
def test (n c u e d w : Nat) : Bool :=
  (Rule.ofNat n).next (n.testBit c) (n.testBit u) (n.testBit e) (n.testBit d) (n.testBit w)

def passes (n : Nat) : Bool :=
  !test n 6 1 2 5 2 && test n 6 2 1 4 5 &&
  test n 6 4 1 1 2 && test n 6 2 2 5 5 &&
  !test n 0 0 0 2 2 && !test n 0 0 0 0 1

set_option maxHeartbeats 0
set_option maxRecDepth 48000
theorem count : ∀ i : Fin 4096, passes i → i.val ∈ [453,461] := by
  decide +kernel

theorem unique (n : Nat) (hn : n < 4096) :
    run n 2 (draw H) = draw (pose (1,1) .eye H) ↔ n ∈ [453,461] := by
  constructor
  · intro h
    have pt (x y : Int) : run n 2 (draw H) x y = draw (pose (1,1) .eye H) x y :=
      congrFun (congrFun h x) y
    have a : test n 6 1 2 5 2 = false := pt 1 0
    have b : test n 6 2 1 4 5 = true  := pt 3 2
    have c : test n 6 4 1 1 2 = true  := pt 3 4
    have d : test n 6 2 2 5 5 = true  := pt 2 1
    have e : test n 0 0 0 2 2 = false := pt 3 0
    have f : test n 0 0 0 0 1 = false := pt 5 4
    apply count ⟨n,hn⟩
    change passes n = true
    rw [passes,a,b,c,d,e,f]
    rfl
  · intro h
    exact freeH n h .eye

#print axioms unique
end CA.Gate.Flight
