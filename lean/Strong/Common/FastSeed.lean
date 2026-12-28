import PocketRead
import PhysicalSeed

/-! Practical random access to the seed. The long delay banks use
closed-form addressing. Runtime depends on the finite wiring table and
input width, without a loop over any physical distances. -/
namespace CA.Gate.Node.System
open Assembly Wire Fabric Fabric.Path
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace Fast

def motif (a : Anchor) (t x y : Int) : Code → Bool
  | .line _ => false
  | .turn s u => ((startAt a.p a.m 256).place (elbow s u 0 0)).quiet t x y
  | .pack D => packedAt a.p a.m D t x y

theorem motif_eq (a : Anchor) (c : Code) (h : c.ok=true) (t x y : Int) :
    motif a t x y c = (make a (fun _ => false) c h).l.quiet t x y := by
  cases c with
  | line n => rfl
  | turn s u => rfl
  | pack D => exact (packed_eq _ _ _ _ _ (budget h) _ _ _).symm

def fixed (a : Anchor) (c : Code) (x y : Int) : Bool :=
  Start.boxed (Guard.region a c) x y && c.ok && motif a (age a.g 0) x y c

theorem fixed_eq (a : Anchor) (c : Code) (x y : Int) :
    fixed a c x y = Start.fixed a c x y := by
  unfold fixed Start.fixed
  by_cases h : c.ok=true
  · rw [dif_pos h,motif_eq _ _ h,h]
    split <;> simp_all
  · simp [h]

def walk (a : Anchor) (x y : Int) : List Code → Bool
  | [] => false
  | c::cs => fixed a c x y || walk (advance a c) x y cs

theorem walk_eq (a : Anchor) (x y : Int) (cs : List Code) :
    walk a x y cs = Start.walk a cs x y := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => rw [walk,Start.walk,join,fixed_eq,ih]

def wires (x y : Int) : Bool :=
  Table.rows.any (fun a => walk a.start x y a.code)

theorem wires_eq : wires = Start.wires := by
  funext x y
  simp only [wires,walk_eq,Start.wires]

end Fast

def pixel (w : Loader.Word) (x y : Int) : Bool :=
  Row.static x y || Start.load w x y || Start.clock x y || Fast.wires x y

theorem pixel_eq (w : Loader.Word) : pixel w = physical w := by
  funext x y
  rw [pixel,Fast.wires_eq]
  rfl

theorem pixel_boundary (w : Loader.Word) (x y : Int)
    (h : radius w < dist x y) : pixel w x y = false := by
  rw [pixel_eq]
  exact outside w x y h

#print axioms pixel
#print axioms pixel_eq
#print axioms pixel_boundary
end CA.Gate.Node.System
