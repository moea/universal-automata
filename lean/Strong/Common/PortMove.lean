import PortFence
import Loader

/-! Rigid translations of memory parts and their actual timed pins.
The loader accepts the same physical displacement directly. -/
namespace CA.Fabric.Relocate
open Gate Gate.Assembly

def image (z : Point) (p : Scene) := shift z.1 z.2 p

theorem image_join (z : Point) (p q : Scene) :
    join (image z p) (image z q) = image z (join p q) := rfl

theorem finite (z : Point) (p : Scene) (h : Bounded p) : Bounded (image z p) := by
  obtain ⟨b,ok⟩ := h
  refine ⟨b+dist z.1 z.2,?_⟩
  intro x y far
  apply ok
  unfold dist at far ⊢
  omega

def part {r : Nat} (z : Point) (p : Part r) : Part r where
  body := fun t => image z (p.body t)
  receive := fun t => image z (p.receive t)
  emit := fun t => image z (p.emit t)
  finite := finite z _ p.finite
  step := by
    intro t
    rw [image_join,image_join,image,image,run_shift,p.step]

theorem front_at {r : Nat} (z : Point) (p : Part r) (t : Nat) :
    front (part z p) t = image z (front p t) := rfl

theorem apart {r : Nat} (z : Point) {p q : Part r} (h : Apart p q) :
    Apart (part z p) (part z q) := by
  intro t x y a u v b close
  rw [front_at] at a b
  unfold image shift at a b
  exact h t _ _ a _ _ b (by simp only [Close] at close ⊢; omega)

theorem separated {r : Nat} (z : Point) {ps : List (Part r)} (h : ps.Pairwise Apart) :
    (ps.map (part z)).Pairwise Apart := by
  rw [List.pairwise_map]
  exact h.imp (fun e => apart z e)

def jack (z : Point) (j : Wire.Jack) : Wire.Jack :=
  ⟨(z.1+j.p.1,z.2+j.p.2),j.m,j.long⟩

def signal (z : Point) (a : Signal) : Signal := fun t => image z (a t)

theorem pin_shift (z : Point) (j : Wire.Jack) (g : Nat) (bs : Nat → Bool) :
    signal z (pin j g bs) = pin (jack z j) g bs := by
  funext t
  unfold signal pin
  split
  · cases a : data g bs t
    · rfl
    simp only [jack,Wire.Jack.showAt,onBit,ite_true,along_zero,draw_pose,image]
    funext x y
    unfold shift
    rw [show x-z.1-j.p.1=x-(z.1+j.p.1) by omega,
      show y-z.2-j.p.2=y-(z.2+j.p.2) by omega] <;> rfl
  · rfl

theorem pins (z : Point) (ps : List Signal) (t : Nat) :
    cover ((ps.map (signal z)).map fun f => f t) = image z (cover (ps.map fun f => f t)) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,cover,cover,ih]
    rfl

theorem layer_eq {r : Nat} (z : Point) (ps : List (Part r)) (t : Nat) :
    layer (ps.map (part z)) t = image z (layer ps t) := by
  unfold layer
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,cover,cover,ih,front_at,image_join]

#print axioms pin_shift
#print axioms separated
end CA.Fabric.Relocate

namespace CA.Echo.Port.Cross.Layout
open Gate.Assembly
open Fabric.Relocate (image signal)

def moved (z : Gate.Point) (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461]) :=
  Fabric.Relocate.part z (part d i r hr)

def memory (z : Gate.Point) (d : Traffic) (r : Nat) (hr : r ∈ [453,461]) :=
  (banks d r hr).map (Fabric.Relocate.part z)

theorem memory_sep (z : Gate.Point) (d : Traffic) (r : Nat) (hr : r ∈ [453,461]) :
    (memory z d r hr).Pairwise Fabric.Apart :=
  Fabric.Relocate.separated _ (separated d r hr)

theorem memory_seed (z : Gate.Point) (d : Traffic) (clock : d.W 0 = clockWrite)
    (blank : ∀ i : Index, i≠0 → d.W i 0 = false) (r : Nat) (hr : r ∈ [453,461]) :
    Fabric.layer (memory z d r hr) 0 =
      image z (place 0 (Lead.pair (-16) true)) := by
  rw [memory,Fabric.Relocate.layer_eq,seed d clock blank]

theorem moved_in (z : Gate.Point) (d : Traffic) (clock : d.W 0 = clockWrite)
    (i : Index) (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    (moved z d i r hr).receive t =
      cover (((access d i).map (signal z)).map fun f => f t) := by
  rw [Fabric.Relocate.pins,←clock_input d clock i r hr]
  simp only [moved,Fabric.Relocate.part]

theorem moved_out (z : Gate.Point) (d : Traffic)
    (i : Index) (r : Nat) (hr : r ∈ [453,461]) (t : Nat) :
    (moved z d i r hr).emit t =
      cover (((departures d i).map (signal z)).map fun f => f t) := by
  rw [Fabric.Relocate.pins,←out_pins d i r hr]
  simp only [moved,Fabric.Relocate.part]

theorem translated_bound (z : Gate.Point) (d : Traffic) (i : Index)
    (r : Nat) (hr : r ∈ [453,461]) (t : Nat) (x y : Int)
    (lit : Fabric.front (moved z d i r hr) t x y = true) :
    z.1-z.2+2*height i-268 ≤ x-y ∧ x-y ≤ z.1-z.2+2*height i+268 := by
  rw [moved,Fabric.Relocate.front_at] at lit
  unfold image Gate.shift at lit
  have := support_bank d i r hr t _ _ lit
  omega

theorem translated_clear (z : Gate.Point) (d : Traffic) (i : Index) (r : Nat)
    (hr : r ∈ [453,461]) (p : Fabric.Part r)
    (safe : ∀ t x y, Fabric.front p t x y = true → Free i (phase t) (x-z.1) (y-z.2)) :
    Fabric.Apart (moved z d i r hr) p := by
  intro t x y a u v b close
  rw [moved,Fabric.Relocate.front_at] at a
  unfold image Gate.shift at a
  exact clear_at d i r hr a (safe t u v b) (by simp only [Gate.Close] at close ⊢; omega)

theorem loader_apart (z : Gate.Point) (d : Traffic) (i : Index) (r : Nat)
    (hr : r ∈ [453,461]) (w : Loader.Train) (j : Loader.Index) :
    Fabric.Apart (moved z d i r hr) (Loader.source r hr (Loader.anchor z j) w) := by
  apply translated_clear
  intro t x y h
  have e := Loader.extent _ _ _ _ _ _ _ _ h
  left
  unfold Loader.row at e
  unfold height
  omega

#print axioms memory_sep
#print axioms memory_seed
#print axioms moved_in
#print axioms moved_out
#print axioms translated_clear
#print axioms loader_apart
end CA.Echo.Port.Cross.Layout
