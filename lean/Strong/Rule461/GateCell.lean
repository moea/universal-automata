import GatePins

/-! Node of a timed circuit. Contact lists omit constant-zero pins.
The Boolean equations are constraints on arbitrary signal histories.
There is no bounded time horizon. -/
namespace CA.Gate.Node
open Assembly Fabric Wire

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

abbrev Streams := Nat → Nat → Bool

structure Tap where
  id : Nat
  lag : Bool
  boot : Bool

def Tap.line (i : Nat) : Tap := ⟨i,false,false⟩
def Tap.hold (i : Nat) : Tap := ⟨i,true,false⟩
def Tap.clock : Tap := ⟨1,true,true⟩

def Tap.value (a : Tap) (s : Streams) (q : Nat) : Bool :=
  if a.lag then if q = 0 then a.boot else s a.id (q-1)
  else s a.id q

def Tap.offset (a : Tap) (d : Nat) :=
  if a.lag then Node.Q+d-112 else d-112

def Tap.ok (a : Tap) (d : Nat) :=
  if a.lag then d = 0 ∨ a.boot = false else 112 ≤ d

instance (a : Tap) (d : Nat) : Decidable (a.ok d) := by
  unfold Tap.ok; split <;> infer_instance

structure Contact where
  jack : Jack
  g : Nat
  id : Nat
  deriving DecidableEq

def Contact.signal (s : Streams) (x : Contact) :=
  pin x.jack x.g (s x.id)

def activeOnly (l : List Contact) := l.filter (fun x => x.id != 0)

def present (s : Streams) (t : Nat) (l : List Contact) :=
  cover (l.map (fun x => Contact.signal s x t))

theorem active (s : Streams) (z : ∀ q, s 0 q = false) (t : Nat) (l : List Contact) :
    present s t (activeOnly l) = present s t l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold present activeOnly at *
    rw [List.filter_cons,List.map_cons,cover]
    split
    · rw [List.map_cons,cover,ih]
    · rename_i h
      have eq : a.id = 0 := by simpa using h
      have off : Contact.signal s a t = empty := by
        apply pin_unique
        intro i
        exact Or.inr (by rw [eq,z])
      rw [ih,off]
      funext x y
      simp [join,empty]

structure Cell where
  i : Nat
  slot : Nat
  kind : Kind
  a : Tap
  b : Tap
  out : Nat

namespace Cell
variable (c : Cell)

def d := c.slot * Trunk.pitch
def p := position (translate 1) c.i c.kind

def valid : Prop :=
  c.d + 256 < Node.Q ∧ c.a.ok c.d ∧ c.b.ok c.d
instance : Decidable c.valid := by unfold valid; infer_instance

def equation (s : Streams) : Prop :=
  ∀ q, s c.out q =
    match c.kind with
    | .fork => c.a.value s q
    | .veto => c.b.value s q && !(c.a.value s q)

def station (s : Streams) : Station :=
  ⟨c.kind,c.p,c.d,c.a.value s,c.b.value s⟩

theorem high (s : Streams) (h : c.valid) : (c.station s).offset < Node.Q := by
  change c.d < Node.Q
  have := h.1
  omega

def part (s : Streams) (h : c.valid) := (c.station s).part (c.high s h)

def jack (x : Point) (m : Frame) (k : Int) : Jack :=
  (Jack.mk (c.p.1+x.1,c.p.2+x.2) m false).next k

def src (x : Point) (m : Frame) (tap : Tap) : Contact :=
  ⟨c.jack x m (-128),tap.offset c.d,tap.id⟩

def dst (x : Point) (m : Frame) (k : Int) : Contact :=
  ⟨c.jack x m k,c.d+144,c.out⟩

def receives : List Contact :=
  match c.kind with
    | .veto => [c.src (-13,-15) .swap c.a, c.src (-13,7) .ccw c.b]
    | .fork => [c.src (-10,-3) .eye c.a]

def sends : List Contact :=
  match c.kind with
    | .veto => [c.dst (11,-17) .ccw 104]
    | .fork => [c.dst (-13,-8) .X 108,c.dst (-10,11) .swap 108]

def inputs := activeOnly c.receives
def outputs := activeOnly c.sends

theorem src_signal (s : Streams) (h : c.valid) (x : Point) (m : Frame) (tap : Tap)
    (a : tap.ok c.d) :
    (c.station s).port 0 x m (-128) (tap.value s) = Contact.signal s (c.src x m tap) := by
  have hi := h.1
  change (c.station s).port _ _ _ _ _ =
    pin ((c.station s).jack x m (-128)) (tap.offset c.d) (s tap.id)
  cases lag : tap.lag with
  | false =>
    simp only [Tap.ok,lag,Bool.false_eq_true,ite_false] at a
    have eq : tap.value s = s tap.id := by funext q; simp [Tap.value,lag]
    rw [eq]
    apply Station.direct _ _ _ _ _ _ _ hi (by decide)
    change tap.offset c.d+112 = c.d+0
    simp [Tap.offset,lag]
    omega
  | true =>
    simp only [Tap.ok,lag,ite_true] at a
    apply Station.feedback _ _ _ _ _ _ hi
    · change tap.offset c.d+112 = Node.Q+c.d
      simp [Tap.offset,lag,Node.Q]
      omega
    · intro q
      simp [Tap.value,lag]
    · exact a.elim Or.inl (fun h => Or.inr (by simp [Tap.value,lag,h]))

theorem dst_signal (s : Streams) (h : c.valid) (x : Point) (m : Frame) (k : Int) :
    (c.station s).port 256 x m k (s c.out) = Contact.signal s (c.dst x m k) := by
  apply Station.direct _ _ _ _ _ _ _ h.1 (by decide)
  change c.d+144+112 = c.d+256
  omega

theorem source (s : Streams) (h : c.valid) (z : ∀ q, s 0 q = false) (t : Nat) :
    (c.part s h).receive t = present s t c.inputs := by
  rw [inputs,active _ z,part,Station.incoming]
  have a := c.src_signal s h (-13,-15) .swap c.a h.2.1
  have b := c.src_signal s h (-13,7) .ccw c.b h.2.2
  have f := c.src_signal s h (-10,-3) .eye c.a h.2.1
  unfold Station.arrivals
  change cover ((match c.kind with
    | .veto => [(c.station s).port 0 (-13,-15) .swap (-128) (c.a.value s),
                (c.station s).port 0 (-13,7) .ccw (-128) (c.b.value s)]
    | .fork => [(c.station s).port 0 (-10,-3) .eye (-128) (c.a.value s)]).map (fun u : Signal => u t)) = _
  rw [a,b,f]
  cases ht : c.kind <;> simp only [receives,present,ht,List.map_cons,List.map_nil]

theorem target (s : Streams) (h : c.valid) (z : ∀ q, s 0 q = false)
    (ok : c.equation s) (t : Nat) :
    (c.part s h).emit t = present s t c.outputs := by
  rw [outputs,active _ z,part,Station.outgoing]
  unfold Station.departures
  have kind : (c.station s).c = c.kind := rfl
  rw [kind]
  unfold present sends
  cases ht : c.kind with
  | veto =>
    have e : (fun q => (c.station s).b q && !((c.station s).a q)) = s c.out := by
      funext q
      rw [ok,ht]
      rfl
    simp only [e,dst_signal c s h,List.map_cons,List.map_nil]
  | fork =>
    have e : (c.station s).a = s c.out := by
      funext q
      rw [ok,ht]
      rfl
    simp only [e,dst_signal c s h,List.map_cons,List.map_nil]

theorem disjoint (b : Cell) (s : Streams) (h : c.valid) (g : b.valid) (ne : c.i ≠ b.i) :
    Apart (c.part s h) (b.part s g) :=
  Station.row_apart _ _ _ _ (translate 1) c.i b.i rfl rfl ne

theorem dark (s : Streams) (h : c.valid) (ne : c.i ≠ 1) (t : Nat) :
    front (c.part s h) t 0 0 = false :=
  Station.row_dark _ _ c.i 1 rfl ne t

#print axioms source
#print axioms target
#print axioms disjoint
#print axioms dark
end Cell
end CA.Gate.Node
