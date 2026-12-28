import Host
import GateSystem
import GateDrawing
import GateLoad
import PortDrawing

/-! All pairings involving devices, storage, and the finite loader are
isolated throughout the actual execution, for any choice of input.
Only trip-to-trip clearance and equality of the two endpoint sets are
parameters of the final physical theorem in this module. -/
namespace CA.Gate.Node.System
open Assembly Fabric Fabric.Path
open Echo.Port.Cross.Layout (Traffic moved memory_sep loader_apart)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

def independent (s : Node.Streams) :=
  (network s).Pairwise (fun a b => Apart a.part b.part)

theorem route_guards (s : Node.Streams) (v : Trip) (hv : v ∈ network s) :
    Guard.Protects v.part ∧
    ∀ j b, Apart (Guard.load j b) v.part := by
  obtain ⟨⟨a,ha⟩,_,inside⟩ := List.mem_flatMap.mp hv
  exact ⟨Guard.complete a ha (s a.id) v inside,Guard.Launch.complete a ha (s a.id) v inside⟩

theorem loaded_mem (w : Fin 10 → Loader.Train) (p : Part hostRule) (h : p ∈ loaded w) :
    ∃ j, p = Guard.load j (w j) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact ⟨j,rfl⟩

theorem banks_mem (d : Traffic) (p : Part hostRule) (h : p ∈ banks d) :
    ∃ i, p = moved (translate 1) d i hostRule (by decide) := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨i,rfl⟩

theorem guardedPart (w : Fin 10 → Loader.Train) (d : Traffic) (s : Node.Streams)
    (p : Part hostRule) (h : p ∈ loaded w ++ banks d ++ paths s) :
    Guard.Protects p := by
  simp only [List.mem_append] at h
  rcases h with (h|h)|h
  · obtain ⟨j,rfl⟩ := loaded_mem w p h
    exact Guard.loader_guard _ _
  · obtain ⟨i,rfl⟩ := banks_mem d p h
    exact Guard.memory_guard _ _
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact (route_guards _ _ hv).1

theorem symmetry {a b : Part hostRule} (h : Apart a b) : Apart b a := by
  intro t x y e u v f near
  apply h t u v f x y e
  simp only [Close] at near ⊢
  omega

theorem external (w : Fin 10 → Loader.Train) (d : Traffic) (s : Node.Streams)
    (h : independent s) : (loaded w ++ banks d ++ paths s).Pairwise Apart := by
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨Loader.separated _ _ _ _,memory_sep _ _ _ _,?_⟩,?_,?_⟩
  · intro p hp q hq
    obtain ⟨j,rfl⟩ := loaded_mem w p hp
    obtain ⟨i,rfl⟩ := banks_mem d q hq
    exact symmetry (loader_apart _ _ _ _ _ _ _)
  · rw [paths,List.pairwise_map]
    exact h
  · intro p hp q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨j,rfl⟩ := loaded_mem w p hp
      exact (route_guards _ _ hv).2 _ _
    · obtain ⟨i,rfl⟩ := banks_mem d p hp
      exact Echo.Port.Cross.Layout.Guard.complete _ _ hv d i

theorem full (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : independent a.s) : (fabric a d w).Pairwise Apart := by
  change (Row.bank a :: (loaded w ++ banks d ++ paths a.s)).Pairwise Apart
  rw [List.pairwise_cons]
  exact ⟨fun p hp => Row.standard.clearance a p
    (fun i => (guardedPart _ _ _ p hp).1 a i),external _ _ _ h⟩

theorem sample (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (t : Nat) : layer (fabric a d w) t 0 0 = true ↔ front (Row.bank a) t 0 0 = true := by
  rw [layer,components]
  change (∃ p ∈ Row.bank a :: (loaded w ++ banks d ++ paths a.s), _) ↔ _
  constructor
  · rintro ⟨p,h,e⟩
    rcases List.mem_cons.mp h with rfl|hp
    · exact e
    rw [(guardedPart _ _ _ p hp).2 t] at e
    exact False.elim (Bool.false_ne_true e)
  · exact fun h => ⟨_,List.mem_cons_self,h⟩

def Autonomous (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train) : Prop :=
  Bounded (seed a d w) ∧
  (∀ t, run hostRule (2*t) (seed a d w) = layer (fabric a d w) t) ∧
  ((∃ t, run hostRule (2*t) (seed a d w) 0 0 = true) ↔ ∃ q, Board.out_halt (a.e q) = true)

theorem autonomous (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment a.s d w) (clock : d.W 0 = Echo.Port.clockWrite)
    (m : Matches a.s) (k : independent a.s) : Autonomous a d w := by
  obtain ⟨bounded,orbit⟩ := execute _ (full a d w k) (handoff a d w h clock m)
  refine ⟨bounded,orbit,Iff.trans ?_ (Row.observer a)⟩
  apply exists_congr
  intro t
  rw [seed,orbit]
  exact sample _ _ _ _

#print axioms route_guards
#print axioms full
#print axioms sample
#print axioms autonomous
end CA.Gate.Node.System
