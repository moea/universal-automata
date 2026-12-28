import PortFabric
import Timed

/-! A pin list in exactly the timed wiring format for the memory. At
slot zero the only possible input is the in-flight clock pair already
present at physical time zero. Subsequent write and probe inputs are
one-slot feedback. Reply and through outputs use direct timing. -/
namespace CA.Echo.Port.Cross.Layout
open Gate.Assembly
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def jack (i : Index) (p : Gate.Point) (m : Gate.Frame) : CA.Wire.Jack :=
  ⟨(p.1+(height i-20),p.2+(-height i-20)),m,false⟩

theorem jack_draw (i : Index) (p : Gate.Point) (m : Gate.Frame) (b : Bool) :
    Gate.draw (Gate.onBit b ((jack i p m).showAt 0)) =
      place i (Gate.draw (Gate.packet p m b)) := by
  cases b
  · rfl
  simp only [Gate.packet,Gate.onBit,ite_true,CA.Wire.Jack.showAt,jack,Gate.along_zero,
    Bool.false_eq_true,ite_false,Gate.draw_pose,place]
  funext x y
  unfold Gate.shift
  rw [show x-(p.1+(height i-20))=x-(height i-20)-p.1 by omega,
      show y-(p.2+(-height i-20))=y-(-height i-20)-p.2 by omega]

theorem pin_eq (i : Index) (p : Gate.Point) (m : Gate.Frame) (g u lag : Nat)
    (time : g+112=lag*period+u) (hi : u < period)
    (early : lag=0 ∨ lag=1 ∧ u=0) (b : Stream) (t : Nat) :
    Fabric.pin (jack i p m) g (fun j => b (j+lag)) t =
      if phase t = u then place i (Gate.draw (Gate.packet p m (b (epoch t)))) else dark := by
  split
  · rename_i h
    let j := epoch t-lag
    have e : epoch t = j+lag := by
      unfold j
      unfold epoch phase period at *
      omega
    have atj : t=g+j*Fabric.Q := by
      unfold Fabric.Q
      unfold epoch phase period at *
      omega
    rw [e]
    exact (atj ▸ Fabric.at_edge (jack i p m) g j (fun n => b (n+lag))).trans (jack_draw _ _ _ _)
  · rename_i h
    apply Fabric.pin_unique
    intro j
    left
    unfold Fabric.Q
    unfold phase period at *
    omega

def throughIn (d : Traffic) (i : Index) (w : Wire) : Fabric.Signal :=
  Fabric.pin (jack i (w.pos (w.t-128)) w.dir) (w.t-112) (fun q => d.buses q w.bus)

def throughOut (d : Traffic) (i : Index) (w : Wire) : Fabric.Signal :=
  Fabric.pin (jack i (w.pos (w.t+128)) w.dir) (w.t+144) (fun q => d.buses q w.bus)

private theorem room (i : Index) (w : Wire) (hw : w ∈ routes i) :
    256 < w.t ∧ w.t+256 < period := by
  have h := (checks _ _ (checked i)).1 w hw
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold period
  omega

theorem through_in (d : Traffic) (i : Index) (t : Nat) (w : Wire) (hw : w ∈ routes i) :
    throughIn d i w t =
      if arriving (phase t-128) w then place i (w.atTime (d.buses (epoch t)) (phase t-128))
      else dark := by
  obtain ⟨lo,hi⟩ := room i w hw
  have h := pin_eq i (w.pos (w.t-128)) w.dir (w.t-112) w.t 0
    (by omega) (by omega) (.inl rfl) (fun q => d.buses q w.bus) t
  change throughIn d i w t = _ at h
  rw [h]
  unfold arriving
  simp only [decide_eq_true_eq]
  split
  · rename_i eq
    rw [eq,Nat.sub_add_cancel (show 128 ≤ w.t by omega)]
    simp only [ite_true,Wire.atTime]
  split
  · omega
  rfl

theorem through_out (d : Traffic) (i : Index) (t : Nat) (w : Wire) (hw : w ∈ routes i) :
    throughOut d i w t =
      if leaving (phase t-128) w then place i (w.atTime (d.buses (epoch t)) (phase t-128))
      else dark := by
  obtain ⟨lo,hi⟩ := room i w hw
  have h := pin_eq i (w.pos (w.t+128)) w.dir (w.t+144) (w.t+256) 0
    (by omega) hi (.inl rfl) (fun q => d.buses q w.bus) t
  change throughOut d i w t = _ at h
  rw [h]
  unfold leaving
  simp only [decide_eq_true_eq]
  split
  · rename_i eq
    rw [show phase t-128=w.t+128 by omega]
    simp only [ite_true,Wire.atTime]
  split
  · omega
  rfl

private theorem family (i : Index) (ws : List Wire) (f : Wire → Fabric.Signal) (t a : Nat)
    (pick : Wire → Bool) (b : Inputs)
    (step : ∀ w ∈ ws, f w t = if pick w then place i (w.atTime b a) else dark) :
    cover ((ws.map f).map fun z => z t) = place i (cover (beams (ws.filter pick) b a)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,List.map_cons,cover,step w (by simp),ih (fun v hv => step v (by simp [hv])),
      List.filter_cons]
    split
    · rw [place_join]
      rfl
    rw [Lead.blank_join]

def arrivals (d : Traffic) (i : Index) : List Fabric.Signal :=
  Fabric.pin (jack i (-108,149) .Y) (period-112) (fun q => d.W i (q+1)) ::
  Fabric.pin (jack i (149,-108) .X) (period-112) (fun q => d.W i (q+1)) ::
  Fabric.pin (jack i (9890,10153) .Y) (period-112) (fun q => d.A i (q+1)) ::
  (routes i).map (throughIn d i)

def departures (d : Traffic) (i : Index) : List Fabric.Signal :=
  Fabric.pin (jack i (10146,9897) .Y) 144 (reply (d.W i) (d.A i)) ::
  (routes i).map (throughOut d i)

theorem in_pins (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    (part d i r hr).receive t = cover ((arrivals d i).map fun z => z t) := by
  change place i (receive d i (epoch t) (phase t)) = _
  have put (p : Gate.Point) (m : Gate.Frame) (b : Stream) :=
    pin_eq i p m (period-112) 0 1 (by decide) (by decide) (.inr ⟨rfl,rfl⟩) b t
  have through := family i (routes i) (throughIn d i) t (phase t-128) (arriving (phase t-128))
    (d.buses (epoch t)) (through_in d i t)
  change _ = place i (enter (routes i) (d.buses (epoch t)) (phase t-128)) at through
  rw [arrivals,List.map_cons,List.map_cons,List.map_cons,cover,cover,cover,
    put _ _ (d.W i),put _ _ (d.W i),put _ _ (d.A i),through]
  by_cases early : phase t < 256
  · have blank := (empty_edge 176 (d.W i) (epoch t) _ (checked i)
      (d.buses (epoch t)) (phase t-128) (by omega)).2.1
    rw [blank]
    by_cases z : phase t=0
    · simp only [receive,z,ite_true]
      change place i (join (join (Lead.north (-128) (d.W i (epoch t)))
        (Lead.south (-128) (d.W i (epoch t)))) (Lead.beam 10000 (-128) (d.A i (epoch t)))) = _
      funext x y
      simp only [join,place,Gate.shift,dark,Bool.or_false,Bool.or_assoc]
      rfl
    simp only [receive,z,early,ite_false,ite_true,Lead.blank_join]
  simp only [receive,show phase t≠0 by omega,early,ite_false,Lead.blank_join]

theorem out_pins (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    (part d i r hr).emit t = cover ((departures d i).map fun z => z t) := by
  change place i (emit d i (epoch t) (phase t)) = _
  have p := pin_eq i (10146,9897) .Y 144 256 0 (by decide) (by decide) (.inl rfl)
    (reply (d.W i) (d.A i)) t
  have through := family i (routes i) (throughOut d i) t (phase t-128) (leaving (phase t-128))
    (d.buses (epoch t)) (through_out d i t)
  change _ = place i (exit (routes i) (d.buses (epoch t)) (phase t-128)) at through
  rw [departures,List.map_cons,cover,through]
  simp only [Nat.add_zero] at p
  rw [p]
  by_cases early : phase t ≤ 256
  · have blank := (empty_edge 176 (d.W i) (epoch t) _ (checked i)
      (d.buses (epoch t)) (phase t-128) (by omega)).2.2
    rw [blank]
    by_cases z : phase t=256
    · simp only [emit,z,ite_true,place_join,Lead.join_blank]
      rfl
    simp only [emit,z,show phase t<256 by omega,ite_false,ite_true,Lead.blank_join]
  simp only [emit,show phase t≠256 by omega,show ¬phase t<256 by omega,ite_false,Lead.blank_join]

#print axioms in_pins
#print axioms out_pins

/-- Clock write has no incoming wires. Its only mark is produced by
the two packets in the seed. -/
def access (d : Traffic) (i : Index) : List Fabric.Signal :=
  if i=0 then (arrivals d i).drop 2 else arrivals d i

theorem clock_input (d : Traffic) (clock : d.W 0 = clockWrite)
    (i : Index) (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    (part d i r hr).receive t = cover ((access d i).map fun z => z t) := by
  rw [in_pins,access]
  split
  · rename_i z
    subst i
    have off (p : CA.Wire.Jack) :
        Fabric.pin p (period-112) (fun q => d.W 0 (q+1)) t = dark := by
      apply Fabric.pin_unique
      intro j
      right
      rw [clock]
      exact decide_eq_false (by omega)
    unfold arrivals
    rw [List.map_cons,List.map_cons,cover,cover,off,off,Lead.blank_join,Lead.blank_join]
    rfl
  rfl

theorem seed (d : Traffic) (clock : d.W 0 = clockWrite)
    (blank : ∀ i : Index, i≠0 → d.W i 0 = false) (r : Nat) (hr : r ∈ [453,461]) :
    Fabric.layer (banks d r hr) 0 = place 0 (Lead.pair (-16) true) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [Fabric.layer,Fabric.components]
  constructor
  · rintro ⟨p,hp,lit⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [finite_seed] at lit
    by_cases h : j=0
    · subst j
      rw [clock] at lit
      exact lit
    rw [blank j h,Lead.pair_off] at lit
    exact False.elim (Bool.false_ne_true lit)
  · intro h
    refine ⟨part d 0 r hr,List.mem_map.mpr ⟨0,by decide +kernel,rfl⟩,?_⟩
    rw [finite_seed,clock]
    exact h

theorem support_bank (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461])
    (t : Nat) (x y : Int) (lit : Fabric.front (part d i r hr) t x y = true) :
    2*height i-268 ≤ x-y ∧ x-y ≤ 2*height i+268 := by
  rw [front_at] at lit
  unfold place Gate.shift at lit
  have b := confinement d i r hr (epoch t) (phase t) _ _ lit
  omega

#print axioms clock_input
#print axioms seed
#print axioms support_bank
end CA.Echo.Port.Cross.Layout
