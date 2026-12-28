import GateTerminal
import Fabric

/-! The 461 graph stations as parts of the global physical fabric. Each
wire handoff is a positioned H packet. Node coordinates are the row and
pitch in ../layout.py, with an optional global translation. -/
namespace CA.Gate.Node
open Assembly Fabric

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

theorem same_period : Q = Trunk.period := by decide
theorem same_spacing : S = Trunk.side := rfl

def position (z : Point) (i : Nat) (c : Kind) : Point :=
  let x := (1000 + 60*(i:Int))*(S:Int)
  let y := -100*(S:Int)
  let d := match c with
    | .veto => (1 : Int)
    | .fork => 0
  (z.1+x+y+d,z.2+x-y)

theorem pitch (z : Point) (i j : Nat) (hij : i ≠ j) (a b : Kind) :
    ¬ Close 612 (position z i a) (position z j b) := by
  cases a <;> cases b <;> simp only [position,S,Close,Int.natCast_pow] <;> omega

def observeOrigin : Point := (108,111)
def translate (i : Nat) : Point :=
  let p := position (0,0) i .veto
  (108-p.1,111-p.2)

theorem centered (i : Nat) : position (translate i) i .veto = observeOrigin := by
  simp only [position,translate,observeOrigin,Prod.mk.injEq]
  omega

namespace Station
variable (n : Station)

def part (h : n.offset < Q) : Part 461 where
  body := n.core
  receive := n.inAt
  emit := n.outAt
  finite := n.finite 0
  step := fun t => n.step t h

theorem node_apart (m : Station) (h : n.offset < Q) (g : m.offset < Q)
    (far : ¬ Close 612 n.p m.p) :
    Apart (n.part h) (m.part g) := by
  intro t x y a u v b c
  have d := n.bound t x y a
  have e := m.bound t u v b
  apply far
  simp only [Close] at *
  omega

theorem row_apart (m : Station) (h : n.offset < Q) (g : m.offset < Q)
    (z : Point) (i j : Nat) (hi : n.p = position z i n.c)
    (hj : m.p = position z j m.c) (ne : i ≠ j) :
    Apart (n.part h) (m.part g) := by
  apply n.node_apart m h g
  rw [hi,hj]
  exact pitch _ _ _ ne _ _

theorem row_dark (h : n.offset < Q) (i j : Nat)
    (hi : n.p = position (translate j) i n.c) (ne : i ≠ j) (t : Nat) :
    front (n.part h) t 0 0 = false := by
  cases he : front (n.part h) t 0 0 with
  | false => rfl
  | true =>
    have hb := n.bound t 0 0 he
    rw [hi] at hb
    have no := pitch (translate j) i j ne n.c .veto
    rw [centered] at no
    simp only [Close,observeOrigin] at hb no
    omega

/-- A positioned packet at a given relative diagonal time. -/
def atPort (x : Point) (m : Frame) (k : Int) (b : Bool) : Scene :=
  draw (packet (alongLine (n.p.1+x.1,n.p.2+x.2) m k) m b)

theorem socket (x : Point) (m : Frame) (k : Int) (b : Bool) :
    draw (pose n.p .eye ((pulse x m b).atTime k)) = n.atPort x m k b := by
  cases b
  · rfl
  · simp only [atPort,packet,pulse,onBit,ite_true,Socket.atTime,pose,List.map_map]
    apply congrArg draw
    apply List.map_congr_left
    intro z _
    simp only [Function.comp_def,Frame.act,alongLine,Prod.mk.injEq]
    omega

def port (j : Nat) (x : Point) (m : Frame) (k : Int) (s : Nat → Bool) : Signal :=
  fun t => if n.phase t=j then n.atPort x m k (s (n.epoch t)) else empty

theorem timed (t j : Nat) (x : Point) (m : Frame) (k : Int) (s : Nat → Bool)
    (hi : n.offset + 256 < Q) (hj : j ≤ 256) :
    n.port j x m k s t =
      (if t+112 = Q*(n.epoch t) + n.offset + j
        then n.atPort x m k (s (n.epoch t)) else empty) := by
  have hj' : j < Q := by unfold Q; omega
  have when : n.phase t = j ↔ t+112 = Q*(n.epoch t) + n.offset + j := by
    constructor
    · intro p
      rw [←p]
      exact n.identify _ hi (by omega)
    · exact fun ht => (n.time _ _ _ hj' ht).1
  simp only [port,when]

theorem inactive (t j : Nat) (x : Point) (m : Frame) (k : Int)
    (s : Nat → Bool) (hs : ∀ q, s q = false) :
    n.port j x m k s t = empty := by
  unfold port
  rw [hs]
  split <;> rfl

def arrivals : List Signal :=
  match n.c with
    | .veto => [n.port 0 (-13,-15) .swap (-128) n.a, n.port 0 (-13,7) .ccw (-128) n.b]
    | .fork => [n.port 0 (-10,-3) .eye (-128) n.a]

def departures : List Signal :=
  match n.c with
    | .veto => [n.port 256 (11,-17) .ccw 104 (fun q => n.b q && !(n.a q))]
    | .fork => [n.port 256 (-13,-8) .X 108 n.a,n.port 256 (-10,11) .swap 108 n.a]

theorem join_empty (a : Scene) : join a empty = a := by
  funext x y
  simp [join,empty]

theorem incoming (h : n.offset < Q) (t : Nat) :
    (n.part h).receive t = cover (n.arrivals.map (fun f => f t)) := by
  change n.inAt t = _
  by_cases ht : n.phase t = 0
  · simp only [inAt,ht,ite_true]
    cases hc : n.c with
    | veto =>
      have aux : n.entry (n.epoch t) =
          n.pins (pulse (-13,-15) .swap (n.a (n.epoch t)),
                  pulse (-13,7) .ccw (n.b (n.epoch t))) (-128) := by
        unfold entry
        rw [hc]
        rfl
      rw [aux]
      simp only [arrivals,hc,List.map_cons,List.map_nil,cover,join_empty,
        pins,port,ht,ite_true,socket]
    | fork =>
      have aux : n.entry (n.epoch t) =
          n.pins (pulse (-10,-3) .eye (n.a (n.epoch t)),crossEmpty) (-128) := by
        unfold entry
        rw [hc]
        rfl
      rw [aux]
      simp only [arrivals,hc,List.map_cons,List.map_nil,cover,join_empty,
        pins,port,ht,ite_true,socket]
      exact join_empty _
  · cases hc : n.c <;>
      simp only [inAt,arrivals,hc,List.map_cons,List.map_nil,cover,join_empty,port,ht,ite_false]

theorem outgoing (h : n.offset < Q) (t : Nat) :
    (n.part h).emit t = cover (n.departures.map (fun f => f t)) := by
  change n.outAt t = _
  by_cases ht : n.phase t = 256
  · simp only [outAt,ht,ite_true]
    cases hc : n.c with
    | veto =>
      rw [n.veto_out hc]
      simp only [departures,hc,List.map_cons,List.map_nil,cover,join_empty,
        pins,port,ht,ite_true,socket]
      exact join_empty _
    | fork =>
      rw [n.clock_out hc]
      simp only [departures,hc,List.map_cons,List.map_nil,cover,join_empty,
        pins,port,ht,ite_true,socket]
  · cases hc : n.c <;>
      simp only [outAt,departures,hc,List.map_cons,List.map_nil,cover,join_empty,port,ht,ite_false]

/-- The fixed-origin language recognized by any composed fabric containing
the actual detector. Only the other components' exclusion of that site,
inter-component clearance and wire endpoint matching remain hypotheses. -/
theorem observe (w : List (Part 461)) (paths : Fabric.Pins w) (hw : w.Pairwise Apart)
    (h : n.offset < Q) (hc : n.c = .veto) (hb : ∀ q, n.b q = false) (lo : 256 ≤ n.offset)
    (hp : n.p = observeOrigin) (mem : n.part h ∈ w)
    (safe : ∀ t, ∀ a ∈ w, a ≠ n.part h → front a t 0 0 = false) :
    Bounded (layer w 0) ∧
    ((∃ t, run 461 (2*t) (layer w 0) 0 0 = true) ↔ (∃ q, n.a q = true)) := by
  have sound := compose (r:=461) (by decide) w paths hw
  have hit := n.detector hc hb lo
  have here : n.sample = (0,0) := by unfold sample; rw [hp]; rfl
  rw [here] at hit
  refine ⟨sound.1,sound.2.2.trans (Iff.trans ?_ hit)⟩
  constructor
  · rintro ⟨t,a,ha,bit⟩
    by_cases e : a = n.part h
    · subst a; exact ⟨t,bit⟩
    rw [safe _ _ ha e] at bit
    contradiction
  · rintro ⟨t,bit⟩
    exact ⟨t,n.part h,mem,bit⟩

#print axioms row_apart
#print axioms row_dark
#print axioms incoming
#print axioms outgoing
#print axioms observe

end Station
end CA.Gate.Node
