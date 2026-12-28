import HClips

/-! Compile a timed list of straight flights, elbows and packed delays.
A span begins or ends at a cell, loader, storage port, or storage crossing. -/
namespace CA.Fabric.Path
open Gate Wire
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure Anchor where
  p : Point
  m : Frame
  g : Nat
  deriving DecidableEq

def Anchor.jack (a : Anchor) := input a.p a.m
def Anchor.signal (a : Anchor) (bits : Nat → Bool) := pin a.jack a.g bits

inductive Code where
  | line (n : Nat)
  | turn (s t : Bool)
  | pack (d : Nat)

def Code.duration : Code → Nat
  | .line n => n
  | .turn s t => cornerTime s t
  | .pack d => packedTime d

def Code.ok : Code → Bool
  | .line n => decide (0<n ∧ n<Q)
  | .turn _ _ => true
  | .pack d => decide (511 + 316*Trunk.count ≤ d ∧ 5*d ≤ 4*Q)

def advance (a : Anchor) (c : Code) : Anchor :=
  let g := a.g+c.duration
  match c with
  | .line n => ⟨alongLine a.p a.m n,a.m,g⟩
  | .turn s t => let b := cornerExit a.p a.m s t
                 ⟨b.p,b.m,g⟩
  | .pack _ => ⟨alongLine a.p a.m packedSpan,a.m,g⟩

def final (a : Anchor) : List Code → Anchor
  | [] => a
  | c::cs => final (advance a c) cs

def admissible (prev : Nat) : List Code → Bool
  | [] => true
  | c::cs => (c.ok && decide (prev+c.duration ≤ Q)) && admissible c.duration cs

theorem short_line {n : Nat} (h : (Code.line n).ok=true) : 0<n ∧ n<Q :=
  of_decide_eq_true h

theorem budget {d : Nat} (h : (Code.pack d).ok=true) : Affordable d := by
  have b : 511 + 316*Trunk.count ≤ d ∧ 5*d ≤ 4*Q := of_decide_eq_true h
  constructor <;> omega

def make (a : Anchor) (bits : Nat → Bool) (c : Code) (h : c.ok=true) : Trip :=
  match c with
  | .line n => straight a.p a.m a.g bits n (short_line h).1 (short_line h).2
  | .turn s t => cornerTrip a.p a.m a.g bits s t
  | .pack d => packedTrip a.p a.m a.g bits d (budget h)

structure Built (a : Anchor) (bits : Nat → Bool) (c : Code) (w : Trip) : Prop where
  start : w.src = a.jack
  stop : w.dst = (advance a c).jack
  birth : w.g = a.g
  time : w.n = c.duration
  values : w.bs = bits
  clip : Clipped w

theorem built (a : Anchor) (bits : Nat → Bool) (c : Code) (h : c.ok=true) :
    Built a bits c (make a bits c h) := by
  cases c with
  | line n => exact ⟨rfl,rfl,rfl,rfl,rfl,straight_clip _ _ _ _ _ _ _⟩
  | turn s t => exact ⟨rfl,rfl,rfl,rfl,rfl,corner_clip _ _ _ _ _ _⟩
  | pack d => exact ⟨rfl,rfl,rfl,rfl,rfl,packed_clip _ _ _ _ d (budget h)⟩

theorem Built.receive {a bits c w} (h : Built a bits c w) :
    w.part.receive = a.signal bits := by
  change pin w.src w.g w.bs = _
  rw [h.start,h.birth,h.values]
  rfl

theorem Built.emit {a bits c w} (h : Built a bits c w) :
    w.part.emit = (advance a c).signal bits := by
  change pin w.dst (w.g+w.n) w.bs = _
  rw [h.stop,h.birth,h.time,h.values]
  cases c <;> rfl

theorem Built.meet {a bits c w d v}
    (h : Built a bits c w) (k : Built (advance a c) bits d v)
    (room : c.duration+d.duration ≤ Q) :
    w.part.emit = v.part.receive ∧ Apart w.part v.part := by
  refine ⟨h.emit.trans k.receive.symm,h.clip.handoff k.clip
    (h.stop.trans k.start.symm) ?_ (by rw [h.time,k.time]; exact room)⟩
  rw [h.birth,h.time,k.birth]
  cases c <;> rfl

theorem current {r c cs} (h : admissible r (c::cs)=true) :
    c.ok=true ∧ r+c.duration ≤ Q ∧ admissible c.duration cs=true := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def compile (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs=true) : List Trip :=
  match cs with
  | [] => []
  | c::rest => make a bits c (current h).1 ::
      compile (advance a c) bits c.duration rest (current h).2.2

def Together (a b : Trip) := a.part.emit=b.part.receive ∧ Apart a.part b.part

def Chained : List Trip → Prop
  | [] => True
  | [_] => True
  | a::b::w => Together a b ∧ Chained (b::w)

theorem compiled_chain (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs=true) :
    Chained (compile a bits r cs h) := by
  induction cs generalizing a r with
  | nil => trivial
  | cons c cs ih =>
    have s := (current h).2.2
    cases cs with
    | nil => trivial
    | cons d ds =>
      exact ⟨(built a bits c (current h).1).meet
        (built _ _ d (current s).1) (current s).2.1,ih _ _ s⟩

def Connected (a b : Signal) (w : List Trip) : Prop :=
  ∀ z, (z=a ∨ ∃ t ∈ w, z=t.part.emit) ↔ (z=b ∨ ∃ t ∈ w, z=t.part.receive)

theorem Connected.cons {a b c : Signal} {t : Trip} {ts : List Trip}
    (h : Connected b c ts) (i : t.part.receive = a) (o : t.part.emit = b) :
    Connected a c (t::ts) := by
  intro z
  have k := h z
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,o,i]
  rw [k,or_left_comm]

theorem compiled_pins (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs=true) :
    Connected (a.signal bits) ((final a cs).signal bits) (compile a bits r cs h) := by
  induction cs generalizing a r with
  | nil => intro z; simp [compile,final]
  | cons c cs ih =>
    have b := built a bits c (current h).1
    exact (ih (advance a c) _ (current h).2.2).cons b.receive b.emit

structure Span where
  bus : Nat
  id : Nat
  start : Anchor
  stop : Anchor
  code : List Code

def Span.check (s : Span) : Bool :=
  (!s.code.isEmpty && admissible 0 s.code) && decide (final s.start s.code = s.stop)

theorem Span.ready (s : Span) (h : s.check=true) : admissible 0 s.code=true ∧
    final s.start s.code=s.stop := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.2,h.2⟩

def Span.trips (s : Span) (h : s.check=true) (bits : Nat → Bool) :=
  compile s.start bits 0 s.code (s.ready h).1

theorem Span.certified (s : Span) (h : s.check=true) (bits : Nat → Bool) :
    Connected (s.start.signal bits) (s.stop.signal bits) (s.trips h bits) ∧
    Chained (s.trips h bits) := by
  obtain ⟨ready,e⟩ := s.ready h
  have k := compiled_pins s.start bits 0 s.code ready
  rw [e] at k
  exact ⟨k,compiled_chain s.start bits 0 s.code ready⟩

end CA.Fabric.Path
