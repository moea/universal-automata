import GateFabric
import Timed

/-! Exact handoff to a timed physical wire. The first slot on a
feedback connection is either empty or already in the clock generator
when the finite seed is placed. -/
namespace CA.Gate.Node.Station
open Assembly Fabric Wire

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

variable (n : Station)

def jack (x : Point) (m : Frame) (k : Int) : Jack :=
  (Jack.mk (n.p.1+x.1,n.p.2+x.2) m false).next k

theorem handoff (x : Point) (m : Frame) (k : Int) (b : Bool) :
    n.atPort x m k b = draw (onBit b ((n.jack x m k).showAt 0)) := by
  rw [jack,at_next,Int.add_zero,show_socket]
  cases b <;> rfl

/-- The common form for a wire at a graph node. The slot number q on
the wire maps to slot q+lag on the node. -/
theorem port_pin (j : Nat) (x : Point) (m : Frame) (k : Int)
    (s bs : Nat → Bool) (g lag : Nat)
    (hi : n.offset + 256 < Node.Q) (hj : j ≤ 256)
    (when : g+112 = Node.Q*lag+n.offset+j)
    (bits : ∀ q, s (q+lag) = bs q)
    (boot : ∀ q, q < lag → 112 ≤ Node.Q*q+n.offset+j → s q = false) :
    n.port j x m k s = pin (n.jack x m k) g bs := by
  funext t
  by_cases ht : n.phase t = j
  · have id := n.identify t hi (by omega)
    rw [ht] at id
    simp only [port,ht,ite_true]
    by_cases hq : lag ≤ n.epoch t
    · let q := n.epoch t-lag
      have eq : n.epoch t=q+lag := by unfold q; omega
      have atq : t=g+q*Fabric.Q := by
        rw [eq,Nat.mul_add] at id
        change t=g+q*Node.Q
        rw [Nat.mul_comm q]
        omega
      rw [eq,bits,handoff]
      exact (atq ▸ (at_edge (n.jack x m k) g q bs).symm)
    · have no : pin (n.jack x m k) g bs t = empty := by
        apply pin_unique
        intro i
        left
        have lt : Node.Q*n.epoch t < Node.Q*lag :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
        omega
      rw [boot _ (by omega) (by omega),no]
      rfl
  · simp only [port,ht,ite_false]
    symm
    apply pin_unique
    intro i
    left
    intro eq
    have past : t+112 = Node.Q*(i+lag)+n.offset+j := by
      change t=g+i*Node.Q at eq
      rw [Nat.mul_add,←Nat.mul_comm i] at *
      omega
    exact ht (n.time _ _ _ (by unfold Node.Q; omega) past).1

theorem direct (j : Nat) (x : Point) (m : Frame) (k : Int)
    (s : Nat → Bool) (g : Nat)
    (hi : n.offset + 256 < Node.Q) (hj : j ≤ 256)
    (when : g+112 = n.offset+j) :
    n.port j x m k s = pin (n.jack x m k) g s := by
  apply n.port_pin j x m k s s g 0 hi hj
  · simpa using when
  · intro q; rfl
  · intro q h; omega

theorem feedback (x : Point) (m : Frame) (s bs : Nat → Bool) (g : Nat)
    (hi : n.offset + 256 < Node.Q) (when : g+112 = Node.Q+n.offset)
    (bits : ∀ q, s (q+1) = bs q) (boot : n.offset=0 ∨ s 0=false) :
    n.port 0 x m (-128) s = pin (n.jack x m (-128)) g bs := by
  apply n.port_pin 0 x m (-128) s bs g 1 hi (by decide) _ bits
  · intro q h hq
    have zero : q=0 := by omega
    subst q
    simp only [Nat.mul_zero] at hq
    exact boot.resolve_left (by omega)
  · simpa using when

#print axioms handoff
#print axioms port_pin
#print axioms direct
#print axioms feedback
end CA.Gate.Node.Station
