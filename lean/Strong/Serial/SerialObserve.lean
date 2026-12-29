import SerialAssembly
import SerialTerminal
import SerialPackets

/-! Enumeration of the initial picture and readout from the single
    storage line. At all times the observer uses the same site. -/
namespace CA.SerialLine.Planar
open Gate Gate.Node Gate.Node.System AnyTick
open Rule54Lean Tag SourceMachine U15Universal
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def sites : Sites :=
  fixedSites ++ SerialLoader.packets (translate 1) (word M z)

theorem draw_sites : draw (sites M z) = plane M z := by
  have e (a b : Sites) : draw (a ++ b) = Gate.Assembly.join (draw a) (draw b) := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp [draw,Gate.Assembly.join]
  rw [sites,e,fixed_correct (row M z),SerialLoader.load_correct]
  rfl

def anySites : Sites := pose (-aim.1,-aim.2) .eye (changed (sites M z))
def anyCell : Scene := shift (-aim.1) (-aim.2) (patch 0 (localView (plane M z)))

theorem any_correct : draw (anySites M z) = anyCell M z := by
  rw [anySites,draw_pose,changed_eq,draw_sites]
  rfl

/-- A point query tests the fixed hardware and the sparse list of packets.
    It traverses neither the enclosing square nor the silent loader slots. -/
def cell : Scene := Gate.Assembly.join foundation
  (draw (SerialLoader.packets (translate 1) (word M z)))

def cellAtAnyTick : Scene := shift (-aim.1) (-aim.2) (patch 0 (localView (cell M z)))

theorem cell_correct : cell M z = draw (sites M z) := by
  rw [cell,SerialLoader.load_correct,draw_sites]
  rfl

theorem cellAtAnyTick_correct : cellAtAnyTick M z = draw (anySites M z) := by
  rw [cellAtAnyTick,cell_correct,draw_sites,any_correct]
  rfl

theorem translated : draw (anySites M z) =
    shift (-aim.1) (-aim.2) (AnyTick.start (row M z) (memory M z) (word M z).train) := by
  rw [any_correct,anyCell,←starts M z]
  rfl

theorem unpatched (h : PinsOK M z) :
    follows (row M z) (memory M z) (word M z).train := by
  intro t
  rw [old,localView,run_shift]
  exact congrArg localView ((installed M z h).2.1 t)

theorem alarm_wire (h : PinsOK M z) :
    (station (row M z)).a = signal hostRule (delay M z) (Stream15.input M z) := by
  change (row M z).s 92 = _
  exact funext fun q => (h q).2.2.2.2.1

theorem unrestricted (h : PinsOK M z) :
    (∃ n, StopsIn (sourceStep M) n z) ↔
    ∃ t, run hostRule t (draw (anySites M z)) 0 0 = true := by
  rw [alarm_iff,←alarm_wire M z h,AnyTick.detects _ _ _ (unpatched M z h)]
  apply exists_congr
  intro t
  rw [translated,run_shift]
  simp only [shift,Int.sub_neg,Int.zero_add]

/-- Measured from the initial finite list. The terminal's phase is
    determined by the serial circuit, independently of tape length. -/
def time (n : Nat) :=
  2*(2^176 * edge (delay M z) n + 32001 * 2^160 + 16) + 9

private theorem unique {X : Type} {f : X → Option X} {x : X} {i j : Nat}
    (a : StopsIn f i x) (b : StopsIn f j x) : i=j := by
  induction a generalizing j with
  | stop h =>
    cases b with
    | stop => rfl
    | more e _ => simp [h] at e
  | more h _ ih =>
    cases b with
    | stop e => simp [h] at e
    | more e rest =>
      rw [h] at e
      cases e
      exact congrArg Nat.succ (ih rest)

theorem at_time (h : PinsOK M z) (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    let g := draw (anySites M z)
    run hostRule (time M z n) g 0 0 = true ∧
    ∀ k, k < time M z n → run hostRule k g 0 0 = false := by
  let a := row M z
  let q := edge (delay M z) n
  have on : (station a).a q = true := by
    rw [alarm_wire M z h,alarm_slot]
    exact ⟨n,stops,rfl⟩
  have first : before (station a) (atSlot (station a) q) := by
    intro i yes
    rw [alarm_wire M z h,alarm_slot] at yes
    obtain ⟨j,hj,rfl⟩ := yes
    rw [unique hj stops]
    exact Nat.le_refl _
  have result := first_hit _ _ _ (unpatched M z h) q on first
  intro g
  have at_origin (k : Nat) :
      run hostRule k g 0 0 =
        run hostRule k (AnyTick.start a (memory M z) (word M z).train) aim.1 aim.2 := by
    rw [show g=draw (anySites M z) from rfl,translated,run_shift,shift]
    simp only [Int.sub_neg,Int.zero_add]
    rfl
  refine ⟨(at_origin _).trans result.1, ?_⟩
  intro k lt
  exact (at_origin k).trans (result.2 k lt)

#print axioms sites
#print axioms anySites
#print axioms draw_sites
#print axioms any_correct
#print axioms unrestricted
#print axioms at_time
end CA.SerialLine.Planar
