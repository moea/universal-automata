import Literal
import FinitePattern
import ZoneBoard
import ZonePulse
import ZonePorts

/-! The installed picture is an explicit function of the source machine.
    The paths and gate bodies are independent of all future signal values.
    The two variable incoming lanes are the only input to the drawing. -/
namespace CA.ZoneLine.Planar
open Gate Gate.Node Gate.Node.System Gate.Assembly Fabric
open Rule54Lean Tag SourceMachine
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

def foundation : Scene := fun x y => panel x y || Start.clock x y || Fast.wires x y

def fixedSites := Pattern.collect (2^160) foundation

theorem fixed_correct (a : Row.Run) : draw fixedSites = foundation := by
  apply Pattern.exact_pattern
  intro x y far
  simp only [foundation,panel_eq,Fast.wires_eq,Row.boundary a _ _ far,
    Start.clock_boundary _ _ far,Start.wires_boundary _ _ far,Bool.or_false]

def picture (w : ZoneLoader.Word) := join foundation (ZoneLoader.load (translate 1) w)

theorem initialized (w : ZoneLoader.Word) (a : Row.Run) :
    seed a (ZoneLoader.traffic a.s w) w.train = picture w := by
  let d := ZoneLoader.traffic a.s w
  rw [seed,fabric,hubs,layer,cat,cat,cat,List.map_singleton,cover_one,Row.startup]
  change join (join (join Row.static (layer (Gate.Node.System.loaded w.train) 0))
    (layer (banks d) 0)) (layer (paths a.s) 0) = _
  rw [Gate.Node.System.loaded,ZoneLoader.load_seed,banks,
    Echo.Port.Cross.Layout.memory_seed _ d (ZoneLoader.clock _ _),Start.paths_seed]
  funext x y
  simp only [picture,foundation,panel_eq,Fast.wires_eq,Start.clock,join,
    Bool.or_assoc,Bool.or_comm]

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def word : ZoneLoader.Word := ⟨Stream15.input M z,zone M z,(zone_ok M z).1,(zone_ok M z).2.2⟩
noncomputable def row := Logic.board (Stream15.input M z) (zone M z)
noncomputable def memory := ZoneLoader.traffic (row M z).s (word M z)
def plane := picture (word M z)

theorem starts : seed (row M z) (memory M z) (word M z).train = plane M z :=
  initialized _ _

theorem exterior (x y : Int) (far : ZoneLoader.radius (word M z) < dist x y) :
    plane M z x y = false := by
  have h : 2^160 < dist x y := by unfold ZoneLoader.radius at far; omega
  simp only [plane,picture,join,foundation,panel_eq,Fast.wires_eq,Row.boundary (row M z) x y h,
    Start.clock_boundary x y h,Start.wires_boundary x y h,
    ZoneLoader.load_boundary _ Start.translation _ x y far,Bool.or_false]

#print axioms foundation
#print axioms fixedSites
#print axioms plane
#print axioms starts
#print axioms exterior
end CA.ZoneLine.Planar
