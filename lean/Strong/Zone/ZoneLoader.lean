import Loader
import ZoneDevice

/-! Finite input of the installed zone controller. Lane 0 conveys the enable
    pulse. Lane 1 conveys the start writes for slot q+1, which are two park
    pulses and the bits of the first word, because its route has a one-slot
    delay. The two Hs writing slot zero are part of the memory seed. -/
namespace CA.ZoneLoader
open Gate Gate.Assembly
open Loader (Train source flight_bounds)
open CA.Echo.Zone
set_option maxHeartbeats 1800000

abbrev Index := Fin 2

def column (j : Index) : Int := (500+6*(j.val:Int))*2^132
-- The 2242-link layout has its top at −(300 + 5·2242) units.
-- The loader inputs stand 50 units above that row.
def row : Int := -11560*2^132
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

/-- The slot of the enable pulse. -/
def enable (a0 : Nat) : Nat := 2^(4*a0+1)-2

/-- The slot of the first bit of the first word. -/
def origin (a0 : Nat) : Nat := u2 a0+12+3*((J0 a0+2)%3)

/-- The start writes after the clock, as a bit for every slot. -/
def startWrites (x : Stream15.Frame) (a0 q : Nat) : Bool :=
  decide (q = u1 a0) || decide (q = u2 a0) ||
    (decide (origin a0 ≤ q) && decide ((q-origin a0)%384 = 0) &&
      Stream15.Serial.bit x.row ((q-origin a0)/384))

/-- An input frame with a first zone that is long enough for its word. -/
structure Word where
  x : Stream15.Frame
  a0 : Nat
  first : 8 ≤ a0
  fit : 8192*(x.row.length+2) ≤ dly (J0 a0)

theorem start_writes (x : Stream15.Frame) (a0 q : Nat) (pos : q ≠ 0) :
    startWrites x a0 q = true ↔ LW x a0 q := by
  unfold startWrites LW
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ((e|e)|⟨⟨lo,m⟩,b⟩)
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr ⟨(q-origin a0)/384,b,by unfold origin at *; omega⟩))
  · rintro (e|e|e|⟨i,b,e⟩)
    · exact absurd e pos
    · exact .inl (.inl e)
    · exact .inl (.inr e)
    · have d : q-origin a0 = 384*i := by unfold origin; omega
      refine .inr ⟨⟨by unfold origin; omega,by rw [d]; omega⟩,?_⟩
      rw [d,Nat.mul_div_cancel_left _ (by decide)]
      exact b

def Word.size (w : Word) := 2^(4*w.a0+1)

def Word.bit (w : Word) (j : Index) (q : Nat) : Bool :=
  if j = 0 then decide (q = enable w.a0) else startWrites w.x w.a0 (q+1)

theorem Word.early (w : Word) (j : Index) (q : Nat) (on : w.bit j q = true) :
    q+1 < w.size := by
  have big := Nat.two_pow_pos (4*w.a0)
  unfold Word.size
  rw [Nat.pow_succ]
  unfold Word.bit at on
  split at on
  · have e : q = enable w.a0 := of_decide_eq_true on
    unfold enable at e
    rw [Nat.pow_succ] at e
    omega
  · have z := start_zone w.x w.a0 w.first w.fit (q+1)
      ((start_writes _ _ _ (by omega)).mp on) (by omega)
    have hi := z.2
    have e : 2^(J0 w.a0-1) = 2^(4*w.a0) := by unfold J0; rw [Nat.add_sub_cancel]
    rw [e] at hi
    omega

def Word.train (w : Word) (j : Index) : Train where
  size := w.size
  bits := w.bit j
  finite := by
    intro q h
    apply Bool.eq_false_iff.mpr
    intro on
    have := w.early j q on
    omega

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
#print axioms start_writes
#print axioms load_seed
#print axioms load_boundary
end CA.ZoneLoader
