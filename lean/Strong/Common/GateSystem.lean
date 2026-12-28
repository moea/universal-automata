import Host
import HSignals
import HSignalChain
import GateAggregate

/-! Aggregate handoff and execution for a complete physical controller.
A connection is witnessed by equality of signals at a common site,
epoch, and frame. Empty pins need no connection. -/
namespace CA.Gate.Node.System
open Assembly Fabric Fabric.Path Echo.Port.Cross.Layout
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

theorem execute (w : List (Part hostRule)) (clear : w.Pairwise Apart)
    (hand : ∀ t, signals w Part.emit t = signals w Part.receive t) :
    Bounded (layer w 0) ∧ ∀ t, run hostRule (2*t) (layer w 0) = layer w t := by
  let g := together w clear
  have step : ∀ t, run hostRule 2 (layer w t) = layer w (t+1) := by
    intro t
    rw [←together_front _ clear,←together_front _ clear]
    exact (g.step t).trans (congrArg (join (g.body (t+1))) (hand (t+1)))
  constructor
  · rw [←together_front _ clear]
    exact g.finite
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,show run hostRule (2*t+2) (layer w 0) =
      run hostRule 2 (run hostRule (2*t) (layer w 0)) from iter_add _ _ _ _,ih,step]

theorem cat {α : Type} (l r : List α) (f : α → Scene) :
    cover ((l++r).map f) = join (cover (l.map f)) (cover (r.map f)) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [components,join,Bool.or_eq_true,components,components]
  simp only [List.mem_append,or_and_right,exists_or]

theorem append (l r : List (Part hostRule)) (f : Part hostRule → Signal) (t : Nat) :
    signals (l++r) f t = join (signals l f t) (signals r f t) :=
  cat l r (fun x => f x t)

theorem present_append (s : Node.Streams) (t : Nat) (l r : List Contact) :
    present s t (l++r) = join (present s t l) (present s t r) :=
  cat l r (fun x => Contact.signal s x t)

theorem import_map {α : Type} (l : List α) (f : α → Part hostRule)
    (field : Part hostRule → Signal) (t : Nat) (s : Node.Streams) (contacts : α → List Contact)
    (ok : ∀ i, field (f i) t = present s t (contacts i)) :
    signals (l.map f) field t = present s t (l.flatMap contacts) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.flatMap_cons,present_append]
    change join (field (f i) t) (signals (l.map f) field t) = _
    rw [ok,ih]

def loaded (w : Fin 10 → Loader.Train) :=
  Loader.lanes hostRule (by decide) (translate 1) w

def banks (d : Traffic) := memory (translate 1) d hostRule (by decide)

def hubs (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train) :=
  ([Row.bank a] ++ loaded w) ++ banks d

def paths (s : Node.Streams) := (network s).map Trip.part

def fabric (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train) :=
  hubs a d w ++ paths a.s

def seed (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train) :=
  layer (fabric a d w) 0

theorem load_emit (s : Node.Streams) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment s d w) (t : Nat) :
    signals (loaded w) Part.emit t = present s t loaderSends := by
  simp only [loaded,Loader.lanes,signals,List.map_map,Function.comp_def,
    h.loader,loaderSends,present]

theorem load_receive (w : Fin 10 → Loader.Train) (t : Nat) :
    signals (loaded w) Part.receive t = empty := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [signals,loaded,Loader.lanes,List.map_map,components]
  simp [Loader.source,empty]

theorem bank_emit (s : Node.Streams) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment s d w) (t : Nat) :
    signals (banks d) Part.emit t = present s t bankSends := by
  rw [banks,memory,Echo.Port.Cross.Layout.banks,List.map_map]
  exact import_map _ _ Part.emit t s bankTx (fun i => h.bank_output i t)

theorem bank_receive (s : Node.Streams) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment s d w) (clock : d.W 0 = Echo.Port.clockWrite) (t : Nat) :
    signals (banks d) Part.receive t = present s t bankReceives := by
  rw [banks,memory,Echo.Port.Cross.Layout.banks,List.map_map]
  exact import_map _ _ Part.receive t s bankRx (fun i => h.bank_input clock i t)

theorem one (p : Part hostRule) (field : Part hostRule → Signal) (t : Nat) :
    signals [p] field t = field p t := cover_one _

theorem sends (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment a.s d w) (t : Nat) :
    signals (hubs a d w) Part.emit t = present a.s t allSends := by
  rw [hubs,append,append,one,Row.emits,load_emit _ _ _ h,bank_emit _ _ _ h,
      allSends,present_append,present_append]
  rfl

theorem takes (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment a.s d w) (clock : d.W 0 = Echo.Port.clockWrite) (t : Nat) :
    signals (hubs a d w) Part.receive t = present a.s t allReceives := by
  rw [hubs,append,append,one,Row.receives,load_receive,Station.join_empty,
      bank_receive _ _ _ h clock,allReceives,present_append]
  rfl

def Matches (s : Node.Streams) : Prop :=
  ∀ z, ((∃ x ∈ allSends, z = Contact.signal s x) ∨
      (∃ t ∈ network s, z = t.part.emit)) ↔
    ((∃ x ∈ allReceives, z = Contact.signal s x) ∨
      (∃ t ∈ network s, z = t.part.receive))

theorem packet (s : Node.Streams) (l : List Contact) (f : Part hostRule → Signal)
    (t : Nat) (x y : Int) :
    join (present s t l) (signals (paths s) f t) x y = true ↔
    ∃ z : Signal, ((∃ p ∈ l, z = Contact.signal s p) ∨
      (∃ u ∈ network s, z = f u.part)) ∧ z t x y = true := by
  rw [join,Bool.or_eq_true,present,signals,paths,List.map_map,components,components]
  constructor
  · rintro (⟨p,h,e⟩|⟨u,h,e⟩)
    · exact ⟨_,.inl ⟨p,h,rfl⟩,e⟩
    · exact ⟨_,.inr ⟨u,h,rfl⟩,e⟩
  · rintro ⟨z,(⟨p,h,rfl⟩|⟨u,h,rfl⟩),e⟩
    · exact .inl ⟨p,h,e⟩
    · exact .inr ⟨u,h,e⟩

theorem handoff (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (h : Alignment a.s d w) (clock : d.W 0 = Echo.Port.clockWrite)
    (m : Matches a.s) (t : Nat) :
    signals (fabric a d w) Part.emit t = signals (fabric a d w) Part.receive t := by
  rw [fabric,append,append,sends _ _ _ h,takes _ _ _ h clock]
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [packet,packet]
  exact exists_congr (fun z => and_congr_left (fun _ => m z))

#print axioms execute
#print axioms sends
#print axioms takes
#print axioms handoff
end CA.Gate.Node.System
