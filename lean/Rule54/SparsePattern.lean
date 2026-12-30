import UnrestrictedDirect
import CircuitOccurrence

/-! One observer format for direct and circuit hosts. Both constructions
yield a literal list of coloured offsets fixed before the input is given. -/
namespace CA.Weak

def Observes (r : Rule) (size : Nat) : Prop :=
  ∃ (s : Stamp) (l : List (Int × Int × Bool)), l.length ≤ size ∧
    ∀ z : Instance, z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ l,
      iter r.ca.step t (Occurrence.start s z) (X+p.1) (Y+p.2.1) = p.2.2

namespace Observes
open Detector.Unrestricted

variable {r : Rule}

theorem mono {n m : Nat} (h : Observes r n) (le : n ≤ m) : Observes r m := by
  obtain ⟨s,l,len,e⟩ := h
  exact ⟨s,l,Nat.le_trans len le,e⟩

private theorem length {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (hf : ∀ i, (f i).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons,List.length_append,hf,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

private def blocks (p : Occurrence.Pattern) : List (Int × Int × Bool) :=
  (offsets.filter (fun i => decide (p.lo ≤ i ∧ i ≤ p.hi))).flatMap fun i =>
    (List.range p.g).flatMap fun j : Nat =>
      (List.range p.h).map fun k : Nat => ((p.g:Int)*i+j,(k:Int),p.color i j k)

theorem direct (h : Occurrence.Recognises r) : Observes r 456 := by
  obtain ⟨s,p,bound,e⟩ := h
  refine ⟨s,blocks p,?_,fun z => (e z).1.trans ?_⟩
  · unfold blocks
    rw [length _ _ (p.g*p.h)]
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _)) bound
    · intro i
      rw [length _ _ p.h,List.length_range]
      intro j
      rw [List.length_map,List.length_range]
  · simp only [Occurrence.Pattern.hit,blocks,List.forall_mem_flatMap,List.forall_mem_filter,
      List.forall_mem_map,decide_eq_true_eq,←Int.add_assoc]
    constructor
    · rintro ⟨t,X,Y,f⟩
      exact ⟨t,X,Y,fun i hi b => f i b.1 b.2 hi⟩
    · rintro ⟨t,X,Y,f⟩
      exact ⟨t,X,Y,fun i l u hi => f i hi ⟨l,u⟩⟩

private def probes (c : CircuitOccurrence.Chart) : List (Int × Int × Bool) :=
  (Short.probes.map fun p =>
    ((c.px:Int) - c.W*p.1,((c.H-1:Nat):Int),c.v ^^ p.2)) ++
  (c.guards.map fun g => ((g.1:Int),(g.2.1:Int)-c.H,g.2.2))

theorem chart_list_exact (c : CircuitOccurrence.Chart) :
    ∃ l : List (Int × Int × Bool), l.length = Short.probes.length + c.guards.length ∧
      ∀ u, c.hit r u ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ l,
        iter r.ca.step t u (X+p.1) (Y+p.2.1) = p.2.2 := by
  refine ⟨probes c,by simp [probes],fun u => ?_⟩
  have cancel (v a b : Bool) : (v ^^ a) = b ↔ a = (v ^^ b) := by
    cases v <;> cases a <;> cases b <;> decide
  simp only [CircuitOccurrence.Chart.hit,probes,List.forall_mem_append,
    List.forall_mem_map,Short.hit_iff,Int.zero_add,cancel,Int.add_sub_assoc]

/-- A chart is a nonempty list of at most twelve coloured offsets,
with no restriction on the starting plane. -/
theorem chart_list {c : CircuitOccurrence.Chart} (bound : c.guards.length ≤ 4) :
    ∃ l : List (Int × Int × Bool), 0 < l.length ∧ l.length ≤ 12 ∧
      ∀ u, c.hit r u ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ l,
        iter r.ca.step t u (X+p.1) (Y+p.2.1) = p.2.2 := by
  obtain ⟨l,len,e⟩ := chart_list_exact (r:=r) c
  rw [Short.size.1] at len
  exact ⟨l,by omega,by omega,e⟩

theorem circuit_list {s : Stamp} {c : CircuitOccurrence.Chart}
    (h : ∀ z : Instance, z.halts ↔ c.hit r (Occurrence.start s z))
    (bound : c.guards.length ≤ 4) :
    ∃ l : List (Int × Int × Bool), l.length ≤ 12 ∧
      ∀ z : Instance, z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ l,
        iter r.ca.step t (Occurrence.start s z) (X+p.1) (Y+p.2.1) = p.2.2 := by
  obtain ⟨l,_,len,e⟩ := chart_list (r:=r) bound
  exact ⟨l,len,fun z => (h z).trans (e _)⟩

theorem circuit {s : Stamp} {c : CircuitOccurrence.Chart}
    (h : ∀ z : Instance, z.halts ↔ c.hit r (Occurrence.start s z))
    (bound : c.guards.length ≤ 4) : Observes r 12 :=
  ⟨s,circuit_list h bound⟩

end Observes
end CA.Weak
