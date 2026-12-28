import Host
import GateRow

/-! A simultaneous circuit row is itself a physical component, exposing
only H connections to other components. -/
namespace CA.Fabric
open Gate Gate.Assembly

def signals (w : List (Part hostRule)) (f : Part hostRule → Signal) (t : Nat) :=
  cover (w.map (fun p => f p t))

theorem distribute (w : List (Part hostRule)) (f : Part hostRule → Signal) (t : Nat) :
    join (signals w Part.body t) (signals w f t) =
    cover (w.map (fun p => join (p.body t) (f p t))) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [signals,signals,join,Bool.or_eq_true,components,components,components]
  constructor
  · rintro (⟨p,h,e⟩|⟨p,h,e⟩)
    · exact ⟨p,h,by simp [join,e]⟩
    · exact ⟨p,h,by simp [join,e]⟩
  · rintro ⟨p,h,e⟩
    rw [join,Bool.or_eq_true] at e
    exact e.elim (fun b => .inl ⟨p,h,b⟩) (fun b => .inr ⟨p,h,b⟩)

def together (w : List (Part hostRule)) (hw : w.Pairwise Apart) : Part hostRule where
  body := signals w Part.body
  receive := signals w Part.receive
  emit := signals w Part.emit
  finite := by
    rw [distribute]
    apply bounded_cover
    intro p h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact a.finite
  step := by
    intro t
    rw [distribute,distribute,many 2 _ (light2 hostRule) (diagonal_blank hostRule (by decide))]
    · rw [List.map_map]
      apply congrArg cover
      exact List.map_congr_left (fun p _ => p.step t)
    · rw [List.pairwise_map]
      exact hw.imp (fun h => h t)

theorem together_front (w : List (Part hostRule)) (hw : w.Pairwise Apart) (t : Nat) :
    front (together w hw) t = layer w t := distribute _ _ _

theorem every {α : Type} (l : List α) (f : α → Part hostRule)
    (complete : ∀ i, i ∈ l) (hw : (l.map f).Pairwise Apart) (t : Nat) (x y : Int) :
    front (together (l.map f) hw) t x y = true ↔ ∃ i, front (f i) t x y = true := by
  rw [together_front,layer,List.map_map,components]
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,h⟩; exact ⟨i,complete _,h⟩

end CA.Fabric

namespace CA.Gate.Node.Row
open Assembly Fabric

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

structure Enumeration where
  indices : List Index
  distinct : indices.Pairwise (· ≠ ·)
  complete : ∀ i, i ∈ indices

def standard : Enumeration := ⟨List.finRange 1292,no_dup _,contains _⟩

namespace Enumeration
variable (u : Enumeration)
def group (a : Run) := u.indices.map (part a)
theorem no_contact (a : Run) : (u.group a).Pairwise Apart := by
  rw [group,List.pairwise_map]
  exact u.distinct.imp (fun h => apart a _ _ h)
def bank (a : Run) : Part hostRule := together (u.group a) (u.no_contact a)
def arrivals := u.indices.flatMap (fun i => (cell i).inputs)
def departures := u.indices.flatMap (fun i => (cell i).outputs)

theorem exterior (a : Run) (f : Part hostRule → Signal) (cs : Index → List Contact)
    (t : Nat) (h : ∀ i, f (part a i) t = present a.s t (cs i)) :
    signals (u.group a) f t = present a.s t (u.indices.flatMap cs) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [signals,group,List.map_map,components,present,components]
  constructor
  · rintro ⟨i,hi,e⟩
    change f (part a i) t x y = true at e
    rw [h i,present,components] at e
    obtain ⟨c,hc,lit⟩ := e
    exact ⟨c,List.mem_flatMap.mpr ⟨i,hi,hc⟩,lit⟩
  · rintro ⟨c,hc,lit⟩
    obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hc
    refine ⟨i,hi,?_⟩
    change f (part a i) t x y = true
    rw [h,present,components]
    exact ⟨c,hc,lit⟩

theorem receives (a : Run) (t : Nat) :
    (u.bank a).receive t = present a.s t u.arrivals :=
  u.exterior a Part.receive (fun i => (cell i).inputs) t (fun i => input a i t)

theorem emits (a : Run) (t : Nat) :
    (u.bank a).emit t = present a.s t u.departures :=
  u.exterior a Part.emit (fun i => (cell i).outputs) t (fun i => output a i t)

theorem pixels (a : Run) (t : Nat) (x y : Int) :
    front (u.bank a) t x y = true ↔ ∃ i, front (part a i) t x y = true :=
  every u.indices (part a) u.complete (u.no_contact a) t x y

theorem clearance (a : Run) (p : Part hostRule) (h : ∀ i, Apart (part a i) p) :
    Apart (u.bank a) p := by
  intro t x y e
  obtain ⟨i,hi⟩ := (u.pixels a _ _ _).mp e
  exact h i t x y hi

theorem observer (a : Run) :
    (∃ t, front (u.bank a) t 0 0 = true) ↔ ∃ q, Board.out_halt (a.e q) = true := by
  refine Iff.trans ?_ (detect a)
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,hi⟩ := (u.pixels a _ _ _).mp h
    by_cases k : i.val = 1
    · have e : i=1 := Fin.ext k
      subst i
      exact ⟨t,hi⟩
    rw [dark a i k t] at hi
    exact False.elim (Bool.false_ne_true hi)
  · rintro ⟨t,h⟩
    exact ⟨t,(u.pixels a _ _ _).mpr ⟨1,h⟩⟩

theorem closed (a : Run) (external : List (Part hostRule))
    (wires : Fabric.Pins (u.bank a :: external))
    (disjoint : external.Pairwise Apart)
    (guard : ∀ p ∈ external, ∀ i, Apart (part a i) p)
    (privateSite : ∀ p ∈ external, ∀ t, front p t 0 0 = false) :
    Bounded (layer (u.bank a :: external) 0) ∧
    ((∃ t, run hostRule (2*t) (layer (u.bank a :: external) 0) 0 0 = true) ↔
      ∃ q, Board.out_halt (a.e q) = true) := by
  have hw := List.pairwise_cons.mpr
    (And.intro (fun p hp => u.clearance a p (guard p hp)) disjoint)
  have settled := compose (r:=hostRule) (by decide) _ wires hw
  refine ⟨settled.1,settled.2.2.trans (Iff.trans ?_ (u.observer a))⟩
  constructor
  · rintro ⟨t,p,hp,e⟩
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨t,e⟩
    rw [privateSite p h t] at e
    exact False.elim (Bool.false_ne_true e)
  · rintro ⟨t,h⟩
    exact ⟨t,u.bank a,List.mem_cons_self,h⟩

#print axioms bank
#print axioms receives
#print axioms emits
#print axioms observer
#print axioms closed
end Enumeration

abbrev bank := standard.bank
abbrev arrivals := standard.arrivals
abbrev departures := standard.departures
abbrev receives := standard.receives
abbrev emits := standard.emits
abbrev observer := standard.observer
abbrev closed := standard.closed
end CA.Gate.Node.Row
