import PortBounds
import Schedule
import GateClocked

/-! Whole-plane memory movies. An active movie starts at signed time
−d and ends at e. An idle movie starts at e after a slot and runs up to
the next input leads. The difference between the two endpoint scenes
is exactly the listed H traffic, carried by the other movies. -/
namespace CA.Echo.Port.Lead
open Gate.Assembly Diagonal.Pair.Echo
set_option maxHeartbeats 1200000

theorem slice_finite (k : Nat) (ws : List Nat) (t : Nat) :
    Bounded (slice k ws t 0) := by
  refine ⟨2*t+42,?_⟩
  intro x y far
  by_cases ne : x=y
  · subst y
    unfold Gate.dist at far
    unfold slice field Diagonal.Pair.paint Diagonal.Pair.line
    have vanish (i : Int) (hi : i < -(t:Int) ∨ (t:Int) < i) : state k ws t i = false := by
      unfold state
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        rw [fold,ih,Bool.xor_false]
        unfold item
        split
        · exact Diagonal.Pair.outside _ _ (by omega)
        · rfl
    rw [vanish _ (by omega),vanish _ (by omega)]
    simp
  exact slice_off _ _ _ _ _ _ ne

private theorem join_finite {p z : C} (a : Bounded p) (b : Bounded z) : Bounded (join p z) := by
  obtain ⟨m,c⟩ := a
  obtain ⟨n,d⟩ := b
  refine ⟨max m n,?_⟩
  intro x y far
  rw [join,c _ _ (by omega),d _ _ (by omega)]
  rfl

theorem start_finite (k : Nat) (W A : Stream) (q : Nat) (s : Int) (d : Nat) :
    Bounded (start k W A q s d) := by
  exact join_finite (slice_finite _ _ _)
    (join_finite (join_finite (drawn _) (drawn _)) (drawn _))

def active (z : Setup) (W A : Stream) (ok : Allowed W A) (q d e : Nat)
    (hd : 4 ≤ d) (hi : d ≤ 2^z.k) (he : 5 ≤ e) : Gate.Movie z.r (d+e) where
  first := start z.k W A q z.u d
  last := finish z.k W A q z.u e
  finite := start_finite _ _ _ _ _ _
  transition := slot z.r z.host z.k z.exp z.size W A ok q z.u z.off z.lo z.hi d e hd hi he

def idle (z : Setup) (W : Stream) (q e d : Nat) (hi : e+d ≤ 2^z.k) :
    Gate.Movie z.r (2^z.k - (e+d)) where
  first := spent z.k W q e
  last := waiting z.k W (q+1) d
  finite := slice_finite _ _ _
  transition := gap z.r z.host z.k z.exp W q e d hi

theorem active_bound (z : Setup) (W A : Stream) (ok : Allowed W A) (q d e : Nat)
    (hd : 4 ≤ d) (hi : d ≤ 2^z.k) (he : 5 ≤ e) (t : Nat) (ht : t ≤ d+e)
    (x y : Int) (h : (active z W A ok q d e hd hi he).frame t x y = true) :
    zone z.u (W q) (A q) d e x y :=
  bounds z.r z.host z.k z.exp z.size W A ok q z.u z.off z.lo z.hi d e hd hi t ht x y h

theorem idle_frame (z : Setup) (W : Stream) (q e d : Nat) (hi : e+d ≤ 2^z.k)
    (t : Nat) : (idle z W q e d hi).frame t = spent z.k W q (e+t) :=
  spent_free z.r z.host z.k z.exp W q e t

theorem idle_bound (z : Setup) (W : Stream) (q e d : Nat) (hi : e+d ≤ 2^z.k)
    (t : Nat) (x y : Int) (h : (idle z W q e d hi).frame t x y = true) : x=y := by
  rw [idle_frame] at h
  exact line z.k _ _ _ _ h

theorem opening (z : Setup) (W A : Stream) (ok : Allowed W A) (d e : Nat)
    (hd : 4 ≤ d) (hi : d ≤ 2^z.k) (he : 5 ≤ e) :
    (active z W A ok 0 d e hd hi he).first = pair (-(d:Int)) (W 0) :=
  initial z.k W A ok z.u d

theorem clock_seed (z : Setup) :
    (active z clockWrite clockRead clock_ok 0 16 128 (by decide)
      (by have := z.size; omega) (by decide)).first =
    join (Gate.draw (Gate.packet (4,37) .Y true)) (Gate.draw (Gate.packet (37,4) .X true)) :=
  opening z clockWrite clockRead clock_ok 16 128 _ _ _

theorem raw (z : Setup) (W A : Stream) (ok : Allowed W A) (q : Nat) (hq : 0<q) :
    reply W A q = !(sense z W A q) := by
  unfold sense
  rw [Bool.not_not,sampled z.r z.host z.k z.exp z.size W A ok z.u z.off z.lo z.hi q hq]

/-- The reply packet is the complete difference at the outgoing cut.
The initial slot has no read request and hence no response. -/
theorem hand_out (z : Setup) (W A : Stream) (ok : Allowed W A) (q d e f : Nat)
    (hd : 4 ≤ d) (hi : d ≤ 2^z.k) (he : 5 ≤ e) (gap : e+f ≤ 2^z.k) :
    (active z W A ok q d e hd hi he).last =
      join (idle z W q e f gap).first
        (beam z.u e (if 0<q then !(sense z W A q) else false)) := by
  split
  · rename_i h
    rw [←raw z W A ok q h]
    rfl
  · rename_i h
    have off : reply W A q = false := by
      rw [show q=0 by omega,reply,ok.1]
      rfl
    change join _ (beam _ _ (reply W A q)) = _
    rw [off]
    rfl

theorem hand_in (z : Setup) (W A : Stream) (ok : Allowed W A) (q e f g : Nat)
    (gap : e+f ≤ 2^z.k) (hf : 4 ≤ f) (hg : 5 ≤ g) :
    (active z W A ok (q+1) f g hf (by omega) hg).first =
      join (idle z W q e f gap).last (inbound z.u (-(f:Int)) (W (q+1)) (A (q+1))) := rfl

#print axioms active
#print axioms idle
#print axioms active_bound
#print axioms clock_seed
#print axioms hand_out
#print axioms hand_in
end CA.Echo.Port.Lead
