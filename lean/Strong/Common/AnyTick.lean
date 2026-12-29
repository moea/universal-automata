import RunBeacon
import GateStrong
import SeedList

/-! A single-site observation without a clock. Translate the old terminal to
    the origin, replace its footprint by the new detector, then translate the
    monitored pixel to the origin. Compile separately for each host. -/
namespace CA.AnyTick
open Gate Gate.Node Gate.Node.System
open Rule54Lean Tag SourceMachine
open Echo.Port.Cross.Layout (setup)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def changed (s : Sites) : Sites :=
  let localSites := pose (-observeOrigin.1,-observeOrigin.2) .eye s
  rest 0 ++ localSites.filter fun p => decide (¬ window 0 p.1 p.2)

theorem changed_eq (s : Sites) :
    draw (changed s) = patch 0 (localView (draw s)) := by
  let selected := pose (-observeOrigin.1,-observeOrigin.2) .eye s
  have e : localView (draw s) = draw selected := by rw [draw_pose]; rfl
  funext x y
  rw [e,patch]
  change draw (rest 0 ++ selected.filter (fun p => decide (¬window 0 p.1 p.2))) x y = _
  split
  · rename_i inside
    simp [draw,idle,inside]
  · rename_i outside
    have none : (x,y) ∉ rest 0 := fun h => outside ((tiny 0).1 _ h)
    simp [draw,none,outside]

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)
def sites : Sites := pose (-aim.1,-aim.2) .eye (changed (Strong.sites M z))

/-- Query the modified list without enumerating the fixed hardware. -/
def cell : Scene :=
  shift (-aim.1) (-aim.2) (patch 0 (localView (Strong.cell M z)))

theorem cell_correct : cell M z = draw (sites M z) := by
  rw [sites,draw_pose,changed_eq,Strong.draw_sites,cell,Strong.cell_correct]
  rfl

theorem new_encoder :
    let p := program M z
    draw (sites M z) = shift (-aim.1) (-aim.2) (start p.run p.traffic p.train) := by
  intro p
  rw [sites,draw_pose,changed_eq,Strong.draw_sites,←starts]
  rfl

theorem physical :
    let p := program M z
    follows p.run p.traffic p.train := by
  intro p
  have writes : p.CorrectWrites := Board.Program.consistent (setup hostRule (by decide)) M z
  have live := autonomous p.run p.traffic p.train (p.alignment writes) p.clock_mark
    (matching _) (isolated distinct _)
  intro t
  rw [old,localView,run_shift]
  exact congrArg localView (live.2.1 t)

theorem rule :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
      ∃ t, iter (Rule.ofNat hostRule).ca.step t (draw (sites M z)) 0 0 = true := by
  let p := program M z
  have h : (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
      ∃ q, (station p.run).a q = true :=
    Board.Program.reduction (setup hostRule (by decide)) M z
  rw [h,detects p.run p.traffic p.train (physical M z)]
  apply exists_congr
  intro t
  rw [new_encoder,show iter (Rule.ofNat hostRule).ca.step t = Gate.run hostRule t from rfl,run_shift]
  simp only [shift,Int.sub_neg,Int.zero_add]
  rfl

theorem dual :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
      ∃ t, iter (Rule.ofNat dualRule).ca.step t (neg (draw (sites M z))) 0 0 = false := by
  rw [rule,exchange]
  apply exists_congr
  intro t
  rw [Rule.iter_exch]
  simp [neg]

#print axioms cell
#print axioms sites
#print axioms rule
#print axioms dual
end CA.AnyTick
