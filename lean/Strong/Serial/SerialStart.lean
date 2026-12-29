import Literal
import FinitePattern
import CircuitRow
import SerialPulse
import SerialPorts

/-! The installed picture is an explicit function of the source machine.
    The paths and gate bodies are independent of all future signal values.
    The two variable incoming lanes are the only input to the drawing. -/
namespace CA.SerialLine.Planar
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

def picture (w : SerialLoader.Word) := join foundation (SerialLoader.load (translate 1) w)

theorem initialized (w : SerialLoader.Word) (even : w.m%2=0) (a : Row.Run) :
    seed a (SerialLoader.traffic a.s w even) w.train = picture w := by
  let d := SerialLoader.traffic a.s w even
  rw [seed,fabric,hubs,layer,cat,cat,cat,List.map_singleton,cover_one,Row.startup]
  change join (join (join Row.static (layer (Gate.Node.System.loaded w.train) 0))
    (layer (banks d) 0)) (layer (paths a.s) 0) = _
  rw [Gate.Node.System.loaded,SerialLoader.load_seed,banks,
    Echo.Port.Cross.Layout.memory_seed _ d (SerialLoader.clock _ _ _),Start.paths_seed]
  funext x y
  simp only [picture,foundation,panel_eq,Fast.wires_eq,Start.clock,join,
    Bool.or_assoc,Bool.or_comm]

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

def word : SerialLoader.Word := ⟨delay M z,Stream15.input M z,large _⟩
def row := Logic.board hostRule (delay M z) (Stream15.input M z)
def memory := SerialLoader.traffic (row M z).s (word M z) (enabled M z)
def plane := picture (word M z)

theorem starts : seed (row M z) (memory M z) (word M z).train = plane M z :=
  initialized _ _ _

theorem exterior (x y : Int) (far : SerialLoader.radius (word M z) < dist x y) :
    plane M z x y = false := by
  have h : 2^160 < dist x y := by unfold SerialLoader.radius at far; omega
  simp only [plane,picture,join,foundation,panel_eq,Fast.wires_eq,Row.boundary (row M z) x y h,
    Start.clock_boundary x y h,Start.wires_boundary x y h,
    SerialLoader.load_boundary _ Start.translation _ x y far,Bool.or_false]

#print axioms foundation
#print axioms fixedSites
#print axioms plane
#print axioms starts
#print axioms exterior
end CA.SerialLine.Planar
