import Trunk
/-! Composition through actual port pictures. A component owns an arrival
only at its receiving cut. The pulse at the preceding transmitting cut
is the same set of live cells. Different components can be in different
stages of their local cycles at any given global time. -/
namespace CA.Fabric
open Gate Gate.Assembly

abbrev Signal := Nat → Scene

structure Part (r : Nat) where
  body : Signal
  receive : Signal
  emit : Signal
  finite : Bounded (join (body 0) (receive 0))
  step : ∀ t, run r 2 (join (body t) (receive t)) = join (body (t+1)) (emit (t+1))

variable {r : Nat}

def front (p : Part r) (t : Nat) := join (p.body t) (p.receive t)
def back (p : Part r) (t : Nat) := join (p.body t) (p.emit t)
def layer (w : List (Part r)) (t : Nat) := cover (w.map (fun p => front p t))

/-- Eligible at an endpoint iff the wire contributes exactly its packet.
A wiring certificate consists of two local pin lists per component.
Only membership in the flattened lists matters. -/
structure Pins (w : List (Part r)) where
  arrivals : Part r → List Signal
  departures : Part r → List Signal
  incoming : ∀ p ∈ w, ∀ t, p.receive (t+1) =
    cover ((arrivals p).map (fun f => f (t+1)))
  outgoing : ∀ p ∈ w, ∀ t, p.emit (t+1) =
    cover ((departures p).map (fun f => f (t+1)))
  same : ∀ f, (∃ p ∈ w, f ∈ arrivals p) ↔ ∃ p ∈ w, f ∈ departures p

theorem components {α : Type} (w : List α) (f : α → Scene) (x y : Int) :
    cover (w.map f) x y = true ↔ ∃ p ∈ w, f p x y = true := by
  rw [member_cover]
  constructor
  · rintro ⟨s,h,a⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨p,hp,a⟩
  · rintro ⟨p,h,e⟩
    exact ⟨f p,List.mem_map_of_mem h,e⟩

theorem transfer {w : List (Part r)} (pins : Pins w) (t : Nat) :
    cover (w.map (fun p => back p (t+1))) = layer w (t+1) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [components,layer,components]
  constructor
  · rintro ⟨p,h,e⟩
    rw [back,join,Bool.or_eq_true] at e
    rcases e with a|a
    · exact ⟨p,h,by rw [front,join,Bool.or_eq_true]; exact .inl a⟩
    rw [pins.outgoing p h t,components] at a
    obtain ⟨f,hf,lit⟩ := a
    obtain ⟨q,hq,use⟩ := (pins.same f).mpr ⟨p,h,hf⟩
    refine ⟨q,hq,?_⟩
    rw [front,join,Bool.or_eq_true]
    right
    rw [pins.incoming q hq t,components]
    exact ⟨f,use,lit⟩
  · rintro ⟨p,h,e⟩
    rw [front,join,Bool.or_eq_true] at e
    rcases e with a|a
    · exact ⟨p,h,by rw [back,join,Bool.or_eq_true]; exact .inl a⟩
    rw [pins.incoming p h t,components] at a
    obtain ⟨f,hf,lit⟩ := a
    obtain ⟨q,hq,use⟩ := (pins.same f).mp ⟨p,h,hf⟩
    refine ⟨q,hq,?_⟩
    rw [back,join,Bool.or_eq_true]
    right
    rw [pins.outgoing q hq t,components]
    exact ⟨f,use,lit⟩

def Apart (a b : Part r) := ∀ t, SeparateAt 4 (front a t) (front b t)

def cut (w : List (Part r)) (pins : Pins w) (disjoint : w.Pairwise Apart)
    (t : Nat) : Cut 2 (run r 2) (layer w t) (layer w (t+1)) where
  cells := w.map (fun p => (front p t,back p (t+1)))
  source := by rw [List.map_map]; rfl
  target := by rw [List.map_map]; exact transfer pins t
  separate := by
    rw [List.map_map,List.pairwise_map]
    exact disjoint.imp (fun h => h t)
  local_run := by
    intro c hc
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
    exact p.step t

/-- Finite support, the complete autonomous orbit, and a one-site
observation. No matching of entire planes is required as an input. -/
theorem compose (hr : r ∈ [453,461]) (w : List (Part r))
    (pins : Pins w) (disjoint : w.Pairwise Apart) :
    Bounded (layer w 0) ∧
    (∀ t, run r (2*t) (layer w 0) = layer w t) ∧
    ((∃ t, run r (2*t) (layer w 0) 0 0 = true) ↔
      ∃ t, ∃ p ∈ w, front p t 0 0 = true) := by
  have a := assembled _ hr (layer w) (cut w pins disjoint) (by
    intro c hc
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
    exact p.finite)
  exact ⟨a.1,a.2.1,a.2.2.trans (exists_congr fun t => components _ _ _ _)⟩

/-- Body footprints and a shared flight region. Only permanent obstacles
require spatial exclusion. The entire rest of each path may overlap an
arbitrary number of other paths when assigned a distinct clock phase. -/
structure Zone where
  fixed : Point → Prop
  shared : Point → Prop
  route : Trunk.Route

def Far (a b : Point → Prop) :=
  ∀ x, a x → ∀ y, b y → ¬ Close 4 x y

structure Clear (a b : Zone) : Prop where
  still : Far a.fixed b.fixed
  into : Far a.shared b.fixed
  out : Far a.fixed b.shared
  slots : a.route.phase ≠ b.route.phase

structure Inside (p : Part r) (b : Zone) (origin : Int) : Prop where
  good : b.route.good = true
  bound : ∀ t x y, front p t x y = true →
    b.fixed (x,y) ∨ b.shared (x,y) ∧ Trunk.On b.route ((t:Int)-origin)

theorem protect {p q : Part r} {a b : Zone} {origin : Int}
    (h : Inside p a origin) (k : Inside q b origin) (d : Clear a b) : Apart p q := by
  intro t x y hx i j hi
  rcases h.bound t x y hx with s|⟨s,u⟩ <;> rcases k.bound t i j hi with z|⟨z,v⟩
  · exact d.still _ s _ z
  · exact d.out _ s _ z
  · exact d.into _ s _ z
  · have no := Trunk.gap _ _ h.good k.good d.slots _ _ u v
    omega

#print axioms transfer
#print axioms compose
#print axioms protect
end CA.Fabric
