import PortBanks
import Fabric

/-! A permanent storage-line component for the physical wiring model.
Physical time zero is sixteen diagonal steps before slot zero. All
other cuts are local H handoffs in the same global coordinates. -/
namespace CA.Echo.Port.Cross.Layout
open Gate.Assembly
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def period : Nat := 2^176
def epoch (t : Nat) := (t+112)/period
def phase (t : Nat) := (t+112)%period

theorem phase_step (t : Nat) :
    (epoch (t+1) = epoch t ∧ phase (t+1) = phase t+1 ∧ phase t+1 < period) ∨
    (epoch (t+1) = epoch t+1 ∧ phase (t+1) = 0 ∧ phase t+1 = period) := by
  unfold epoch phase period
  omega

structure Traffic where
  W : Streams
  A : Streams
  ok : ∀ i, Allowed (W i) (A i)
  buses : Nat → Inputs

variable (d : Traffic) (i : Index)

def body (r q u : Nat) : C :=
  if u = 0 then Lead.waiting 176 (d.W i) q 128
  else if u < 256 then Lead.film r 176 (d.W i) (d.A i) q 10000 128 u
  else carry 176 (d.W i) q (routes i) (d.buses q) (u-128)

def receive (q u : Nat) : C :=
  if u = 0 then Lead.inbound 10000 (-128) (d.W i q) (d.A i q)
  else if u < 256 then dark
  else enter (routes i) (d.buses q) (u-128)

def emit (q u : Nat) : C :=
  if u = 256 then Lead.beam 10000 128 (reply (d.W i) (d.A i) q)
  else if u < 256 then dark
  else exit (routes i) (d.buses q) (u-128)

def front (r q u : Nat) := join (body d i r q u) (receive d i q u)
def back (r q u : Nat) := join (body d i r q u) (emit d i q u)

theorem front_film (r q u : Nat) (early : u < 256) :
    front d i r q u = Lead.film r 176 (d.W i) (d.A i) q 10000 128 u := by
  by_cases z : u=0
  · subst u
    rfl
  simp only [front,body,receive,z,early,ite_false,ite_true,Lead.join_blank]

theorem back_film (r : Nat) (hr : r ∈ [453,461]) (q u : Nat)
    (positive : 0<u) (early : u ≤ 256) :
    back d i r q u = Lead.film r 176 (d.W i) (d.A i) q 10000 128 u := by
  by_cases z : u=256
  · subst u
    have result := Lead.film_end r hr 176 (by decide) (by decide)
      (d.W i) (d.A i) (d.ok i) q 10000 (by decide) (by decide) (by decide)
      128 128 (by decide) (by decide) (by decide)
    have begin := (empty_edge 176 (d.W i) q _ (checked i) (d.buses q) 128 (by omega)).1
    change _ = Lead.film r 176 (d.W i) (d.A i) q 10000 128 (128+128)
    rw [result]
    change join (carry 176 (d.W i) q (routes i) (d.buses q) 128)
      (Lead.beam 10000 128 (reply (d.W i) (d.A i) q)) = _
    rw [begin]
    rfl
  simp only [back,body,emit,z,show u≠0 by omega,show u<256 by omega,ite_false,
    ite_true,Lead.join_blank]

theorem front_strip (r : Nat) (hr : r ∈ [453,461]) (q u : Nat) (late : 256 ≤ u) :
    front d i r q u = (cuts r hr i (d.W i) q (d.buses q) (u-128)).first := by
  simp only [front,body,receive,show u≠0 by omega,show ¬u<256 by omega,ite_false]
  exact (strip_first (setup r hr) (d.W i) q _ (checked i) (d.buses q) (u-128)).symm

theorem back_strip (r : Nat) (hr : r ∈ [453,461]) (q u : Nat) (late : 256 ≤ u) :
    back d i r q (u+1) = (cuts r hr i (d.W i) q (d.buses q) (u-128)).last := by
  simp only [back,body,emit,show u+1≠0 by omega,show u+1≠256 by omega,
     show ¬u+1<256 by omega,ite_false,show u+1-128=u-128+1 by omega]
  exact (strip_last (setup r hr) (d.W i) q _ (checked i) (d.buses q) (u-128)).symm

theorem within (r : Nat) (hr : r ∈ [453,461]) (q u : Nat) :
    Gate.run r 2 (front d i r q u) = back d i r q (u+1) := by
  by_cases h : u<256
  · rw [front_film d i r q u h,back_film d i r hr q (u+1) (by omega) (by omega)]
    exact (Lead.cut r 176 (d.W i) (d.A i) q 10000 128 u).run
      (Gate.light2 _) (diagonal_blank _ hr)
  rw [front_strip d i r hr q u (by omega),back_strip d i r hr q u (by omega)]
  exact (cuts r hr i (d.W i) q (d.buses q) (u-128)).transition

theorem wrap (r : Nat) (hr : r ∈ [453,461]) (q : Nat) :
    back d i r q period = back d i r (q+1) 0 := by
  have e := back_strip d i r hr q (period-1) (by decide)
  rw [show period-1+1=period by decide,show period-1-128=2^176-129 by decide] at e
  rw [e]
  exact (Cross.final (setup r hr) (by change 256 ≤ 2^176; decide) (d.W i) q _ (checked i) (d.buses q)).trans
    (Lead.join_blank _).symm

theorem advance (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    Gate.run r 2 (front d i r (epoch t) (phase t)) =
      back d i r (epoch (t+1)) (phase (t+1)) := by
  rw [within d i r hr]
  rcases phase_step t with ⟨a,b,_⟩|⟨a,b,c⟩
  · rw [a,b]
  rw [a,b,c,wrap d i r hr]

theorem boot (r : Nat) (hr : r ∈ [453,461]) :
    front d i r (epoch 0) (phase 0) = Lead.pair (-16) (d.W i 0) := by
  change front d i r 0 112 = _
  rw [front_film d i r 0 112 (by decide)]
  have a := Lead.approach r hr 176 (by decide) (by decide)
    (d.W i) (d.A i) (d.ok i) 0 10000 16 112 (by decide) (by decide)
  exact a.trans (Lead.initial 176 (d.W i) (d.A i) (d.ok i) 10000 16)

#print axioms boot
#print axioms advance

theorem confinement (r : Nat) (hr : r ∈ [453,461]) (q u : Nat) :
    Narrow (front d i r q u) := by
  by_cases h : u < 256
  · rw [front_film d i r q u h]
    exact narrow_active r hr d.W d.A d.ok q 128 (by decide) (by decide) i u h
  rw [front_strip d i r hr q u (by omega)]
  exact narrow_cross r hr d.W q (d.buses q) (u-128) i 0 (by decide)

theorem place_join (i : Index) (p z : C) : join (place i p) (place i z) = place i (join p z) := rfl

private theorem located (i : Index) (p : C) (hp : Bounded p) : Bounded (place i p) := by
  obtain ⟨b,h⟩ := hp
  refine ⟨b + 2*(height i).natAbs + 40,?_⟩
  intro x y far
  unfold place Gate.shift
  apply h
  unfold Gate.dist at far ⊢
  omega

/-- The actual line component uses the physical layout translation.
Its input signals include the three access pins and all packets entering
the bank crossing zone. Outputs include the response and exiting Hs. -/
def part (r : Nat) (hr : r ∈ [453,461]) : Fabric.Part r where
  body := fun t => place i (body d i r (epoch t) (phase t))
  receive := fun t => place i (receive d i (epoch t) (phase t))
  emit := fun t => place i (emit d i (epoch t) (phase t))
  finite := by
    rw [place_join]
    apply located
    change Bounded (front d i r (epoch 0) (phase 0))
    rw [boot d i r hr]
    have b := Lead.finite 176 (d.W i) (d.A i) (d.ok i) 10000 16
    rw [Lead.initial _ _ _ (d.ok i)] at b
    exact b
  step := by
    intro t
    rw [place_join,place_join]
    change Gate.run r 2 (place i (front d i r (epoch t) (phase t))) =
      place i (back d i r (epoch (t+1)) (phase (t+1)))
    rw [place,Gate.run_shift,advance d i r hr]
    rfl

theorem front_at (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    Fabric.front (part d i r hr) t = place i (front d i r (epoch t) (phase t)) := by
  simp only [Fabric.front,part,place_join,front]

theorem finite_seed (r : Nat) (hr : r ∈ [453,461]) :
    Fabric.front (part d i r hr) 0 = place i (Lead.pair (-16) (d.W i 0)) :=
  by rw [front_at,boot d i r hr]

theorem apart (r : Nat) (hr : r ∈ [453,461]) (j : Index) (ne : i ≠ j) :
    Fabric.Apart (part d i r hr) (part d j r hr) := by
  intro t
  rw [front_at,front_at]
  exact Layout.separate ne (confinement d i r hr (epoch t) (phase t))
    (confinement d j r hr (epoch t) (phase t))

def banks (d : Traffic) (r : Nat) (hr : r ∈ [453,461]) :=
  (List.finRange 9).map fun j => part d j r hr

theorem separated (d : Traffic) (r : Nat) (hr : r ∈ [453,461]) :
    (banks d r hr).Pairwise Fabric.Apart := by
  rw [banks,List.pairwise_map]
  have unique : (List.finRange 9).Nodup := by decide +kernel
  exact unique.imp (fun {i j} e => apart d i r hr j e)

#print axioms part
#print axioms finite_seed
#print axioms separated
end CA.Echo.Port.Cross.Layout
