import StaticPath
import GateStartup

/-! A finite, computable seed for the complete layout. Its construction
depends on the input word alone. There is no future signal stream, run,
or oracle among the arguments of the constructor or its support bound. -/
namespace CA.Gate.Node.System
open Assembly Fabric Echo.Port Echo.Port.Cross.Layout
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace Start
def load (w : Loader.Word) : Scene := fun x y =>
  (List.finRange 10).any (fun j =>
    (List.range w.width).any (fun i =>
      w.letter i j &&
        draw (pose (alongLine (Loader.anchor (translate 1) j) .Y
          (-16-((w.T+3*i : Nat):Int)*Fabric.Q)) .Y H) x y))

def clock : Scene := Relocate.image (translate 1) (place 0 (Lead.pair (-16) true))

theorem load_seed (w : Loader.Word) : layer (loaded w.train) 0 = load w := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [loaded,Loader.seed]
  simp only [load,List.any_eq_true,List.mem_range,Bool.and_eq_true,draw,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j,i,hi,e⟩
    exact ⟨j,Row.contains _ _,i,hi,e⟩
  · rintro ⟨j,_,i,hi,e⟩
    exact ⟨j,i,hi,e⟩

theorem translation :
    -(2^150) ≤ (translate 1).1 ∧ (translate 1).1 ≤ 2^150 ∧
    -(2^150) ≤ (translate 1).2 ∧ (translate 1).2 ≤ 2^150 := by decide +kernel

theorem clock_boundary (x y : Int) (far : 2^160 < dist x y) :
    clock x y = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  simp only [clock,Relocate.image,place,shift] at e
  have live := Lead.pair_support _ _ _ _ e
  have hi : height 0 = 40*2^132 := by decide +kernel
  rw [hi] at live
  have := translation
  unfold dist at far
  omega
end Start

def physical (w : Loader.Word) : Scene :=
  join (join (join Row.static (Start.load w)) Start.clock) Start.wires

def radius (w : Loader.Word) := 2^160 + 2*(w.T+3*w.width)*Fabric.Q

theorem seed_eq (a : Row.Run) (d : Traffic) (w : Loader.Word)
    (clock : d.W 0 = clockWrite) (blank : ∀ i, i ≠ 0 → d.W i 0 = false) :
    seed a d w.train = physical w := by
  rw [seed,fabric,hubs,layer,cat,cat,cat,List.map_singleton,cover_one,Row.startup]
  change join (join (join Row.static (layer (loaded w.train) 0))
    (layer (banks d) 0)) (layer (paths a.s) 0) = _
  rw [Start.load_seed,banks,memory_seed _ d clock blank,Start.paths_seed]
  rfl

theorem load_boundary (w : Loader.Word) (x y : Int)
    (far : radius w < dist x y) : Start.load w x y = false := by
  rw [←Start.load_seed,loaded,Loader.lanes,layer]
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨p,hp,e⟩ := components _ _ _ _ |>.mp on
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  rw [Loader.front,Loader.body,components] at e
  obtain ⟨q,hq,live⟩ := e
  have hq := List.mem_range.mp hq
  change q < w.T+3*w.width at hq
  have b := Loader.flight_bounds _ _ _ _ _ _ live
  have := Start.translation
  simp only [Loader.anchor,Loader.column,Loader.row,Loader.due,Fabric.Q] at b
  unfold dist radius Fabric.Q at far
  omega

theorem outside (w : Loader.Word) (x y : Int) (far : radius w < dist x y) :
    physical w x y = false := by
  have strict : 2^160 < dist x y := by unfold radius at far; omega
  simp only [physical,join,Row.boundary Row.trial _ _ strict,load_boundary _ _ _ far,
    Start.clock_boundary _ _ strict,Start.wires_boundary _ _ strict,Bool.or_false]

#print axioms physical
#print axioms seed_eq
#print axioms outside
end CA.Gate.Node.System
