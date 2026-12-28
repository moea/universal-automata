import GateSystem
import SeedBound

/-! Initial contents of all controller wires.  A future launch stream
has no influence on the initial pattern, even if the transport path
contains a delay longer than one period. -/
namespace CA.Gate.Node.System.Start
open Assembly Fabric Fabric.Path Wire
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem idle (v : Trip) (h : 0 < v.g) :
    front v.part 0 = v.l.quiet (age v.g 0) := by
  change join (v.core 0) (v.receive 0) = _
  rw [v.left]
  split
  · have early : number v.g 0 < 0 := by unfold number elapsed Fabric.Q; omega
    simp only [Trip.during,data,if_neg (Int.not_le.mpr early),Link.frame,
      Link.initial,onBit,Bool.false_eq_true,ite_false,List.append_nil]
    exact quiet_run v.proof.checked _
  · rfl

def boxed (b : Guard.Box) (x y : Int) := decide
  (b.l ≤ x+y ∧ x+y ≤ b.r ∧ b.b ≤ x-y ∧ x-y ≤ b.t)

def fixed (a : Anchor) (c : Code) : Scene := fun x y =>
  if boxed (Guard.region a c) x y then
    if h : c.ok=true then (make a (fun _ => false) c h).l.quiet (age a.g 0) x y
    else false
  else false

theorem one (a : Anchor) (bits : Nat → Bool) (c : Code) (h : c.ok=true)
    (pos : 0 < a.g) (x y : Int) :
    front (make a bits c h).part 0 x y = fixed a c x y := by
  unfold fixed
  split
  · have b := (built a bits c h).birth
    rw [idle _ (by rw [b]; exact pos),b]
    try rw [dif_pos h]
    cases c <;> rfl
  · rename_i off
    apply Bool.eq_false_iff.mpr
    intro lit
    exact off (decide_eq_true (Guard.within a bits c h 0 (x,y) lit))

def walk (a : Anchor) : List Code → Scene
  | [] => empty
  | c::cs => join (fixed a c) (walk (advance a c) cs)

theorem scan (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs=true) (pos : 0<a.g) (x y : Int) :
    walk a cs x y = true ↔ ∃ v ∈ compile a bits r cs h, front v.part 0 x y = true := by
  induction cs generalizing a r with
  | nil => simp [walk,empty,compile]
  | cons c cs ih =>
    have g : 0 < (advance a c).g := by cases c <;> simp only [advance] <;> omega
    simp only [walk,join,Bool.or_eq_true,compile,List.mem_cons,or_and_right,exists_or,
      exists_eq_left,one a bits c (current h).1 pos,
      ih (advance a c) c.duration (current h).2.2 g]

def wires : Scene := fun x y =>
  Table.rows.any (fun s => walk s.start s.code x y)

theorem paths_seed (s : Node.Streams) : layer (paths s) 0 = wires := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [layer,components,wires,List.any_eq_true]
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨a,ha⟩,_,hv⟩ := List.mem_flatMap.mp hv
    exact ⟨a,ha,(scan _ (s a.id) _ _ (a.ready (Table.checked a ha)).1
      (drawing a ha).1 x y).mpr ⟨v,hv,e⟩⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨v,hv,lit⟩ := (scan _ (s a.id) _ _ (a.ready (Table.checked a ha)).1
      (drawing a ha).1 x y).mp e
    refine ⟨v.part,List.mem_map_of_mem ?_,lit⟩
    exact List.mem_flatMap.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,hv⟩

theorem walk_boundary (a : Anchor) (cs : List Code) (h : inside a cs=true)
    (x y : Int) (far : 2^160 < dist x y) : walk a cs x y = false := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [inside,Bool.and_eq_true] at h
    have off : boxed (Guard.region a c) x y = false := by
      have box := h.1
      simp only [fits,decide_eq_true_eq] at box
      simp only [boxed,decide_eq_false_iff_not]
      unfold dist at far
      omega
    simp only [walk,join,fixed,off,Bool.false_eq_true,ite_false,
      ih _ h.2,Bool.or_false]

theorem wires_boundary (x y : Int) (far : 2^160 < dist x y) :
    wires x y = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨a,ha,lit⟩ := List.any_eq_true.mp e
  exact Bool.noConfusion ((walk_boundary _ _ (drawing a ha).2 x y far).symm.trans lit)

#print axioms paths_seed
#print axioms wires_boundary
end CA.Gate.Node.System.Start
