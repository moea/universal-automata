import Loader
import SerialMachine

/-! Finite serial input. Lane 0 conveys the enable pulse of slot q.
    Lane 1 conveys the data for slot q+1, because its route has a one-slot
    delay. The two Hs writing slot zero are part of the memory seed. -/
namespace CA.SerialLoader
open Gate Gate.Assembly
open Loader (Train source flight_bounds)
open SerialLine (edge enable inputWrites)
set_option maxHeartbeats 1800000

abbrev Index := Fin 2

def column (j : Index) : Int := (500+6*(j.val:Int))*2^132
-- The 974-link layout has its top at −(300 + 5·974) units.
-- The loader inputs stand 50 units above that row.
def row : Int := -5220*2^132
def anchor (z : Point) (j : Index) : Point :=
  (z.1+column j+row+1,z.2+column j-row)

def lanes (r : Nat) (hr : r ∈ [453,461]) (z : Point) (bs : Index → Train) :=
  (List.finRange 2).map fun j => source r hr (anchor z j) (bs j)

theorem extent (r : Nat) (hr : r ∈ [453,461]) (z : Point) (bs : Train)
    (j : Index) (t : Nat) (x y : Int)
    (h : Fabric.front (source r hr (anchor z j) bs) t x y = true) :
    z.1+z.2+2*column j ≤ x+y ∧ x+y ≤ z.1+z.2+2*column j+2 ∧
      x-y ≤ z.1-z.2+2*row+6 := by
  rw [Loader.front,Loader.body,Fabric.components] at h
  obtain ⟨q,_,live⟩ := h
  have b := flight_bounds _ _ _ _ _ _ live
  simp only [anchor] at b
  omega

theorem separated (r : Nat) (hr : r ∈ [453,461]) (z : Point) (bs : Index → Train) :
    (lanes r hr z bs).Pairwise Fabric.Apart := by
  rw [lanes,List.pairwise_map]
  have nodup : (List.finRange 2).Nodup := by decide +kernel
  apply nodup.imp
  intro i j ne t x y a u v b close
  have e := extent _ _ _ _ _ _ _ _ a
  have f := extent _ _ _ _ _ _ _ _ b
  simp only [Close,column] at e f close
  omega

structure Word where
  m : Nat
  x : Stream15.Frame
  big : max 114 (36*x.row.length+49)+1 ≤ 2^m

def Word.size (w : Word) := edge w.m 0

def Word.bit (w : Word) (j : Index) (q : Nat) : Bool :=
  if j = 0 then decide (q=enable w.m) else inputWrites w.m w.x (q+1)

def Word.train (w : Word) (j : Index) : Train where
  size := w.size
  bits := w.bit j
  finite := by
    intro q h
    change edge w.m 0 ≤ q at h
    rw [bit,SerialLine.loaded w.big _ (by omega)]
    have later : q ≠ enable w.m := by
      have := Nat.two_pow_pos w.m
      unfold enable
      unfold edge Echo.start at h
      rw [Nat.add_zero] at h
      omega
    simp [later]

theorem supply (w : Word) (q : Nat) :
    (w.bit 0 q,w.bit 1 q) =
      ((SerialLine.head ((SerialLine.train w.m w.x).drop q)).1,
       (SerialLine.head ((SerialLine.train w.m w.x).drop (q+1))).2) := by
  rw [SerialLine.supply w.big,SerialLine.supply w.big]
  rfl

/-- An explicit finite union of H packets expressed in the loader coordinates. -/
def load (z : Point) (w : Word) : Scene := fun x y =>
  (List.finRange 2).any fun j =>
    (List.range w.size).any fun q =>
      w.bit j q && draw (pose (alongLine (anchor z j) .Y (-16-(q:Int)*Fabric.Q)) .Y H) x y

theorem load_seed (r : Nat) (hr : r ∈ [453,461]) (z : Point) (w : Word) :
    Fabric.layer (lanes r hr z w.train) 0 = load z w := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  have here (p : Point) (q : Nat) : Loader.launch p q 0 = alongLine p .Y (-16-(q:Int)*Fabric.Q) := by
    unfold Loader.launch Loader.due
    simp only [Int.natCast_add,Int.natCast_mul]
    congr 1
    omega
  have shot (j : Index) (q : Nat) : Loader.waiting (anchor z j) (w.train j) 0 q x y =
      (w.bit j q && draw (pose (alongLine (anchor z j) .Y (-16-(q:Int)*Fabric.Q)) .Y H) x y) := by
    rw [Loader.waiting,if_pos (by unfold Loader.due; omega),Loader.shot,here]
    simp only [packet,onBit,Word.train]
    by_cases b : w.bit j q = true <;> simp [b,draw]
  rw [Fabric.layer,lanes,List.map_map]
  simp only [Function.comp_def,Loader.front,Loader.body,Fabric.components,shot,load,List.any_eq_true]
  rfl

def radius (w : Word) := 2^160 + 2*w.size*Fabric.Q

theorem load_boundary (z : Point)
    (translation : -(2^150) ≤ z.1 ∧ z.1 ≤ 2^150 ∧ -(2^150) ≤ z.2 ∧ z.2 ≤ 2^150)
    (w : Word) (x y : Int) (far : radius w < dist x y) : load z w x y = false := by
  rw [←load_seed 453 (by decide),lanes,Fabric.layer]
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨p,hp,e⟩ := Fabric.components _ _ _ _ |>.mp on
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  rw [Loader.front,Loader.body,Fabric.components] at e
  obtain ⟨q,hq,live⟩ := e
  have hq := List.mem_range.mp hq
  change q < w.size at hq
  have b := flight_bounds _ _ _ _ _ _ live
  simp only [anchor,column,row,Loader.due,Fabric.Q] at b
  unfold dist radius Fabric.Q at far
  omega

#print axioms separated
#print axioms supply
#print axioms load_seed
#print axioms load_boundary
end CA.SerialLoader
