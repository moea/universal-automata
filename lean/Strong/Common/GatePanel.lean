import StationLayout
import GateTable

/-! Discharge the station obligations for every entry of the chosen
physical table. The circuit semantics comes from StationLayout. -/
namespace CA.Gate.Node.Row
open Assembly Fabric
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

def legal (i : Index) : Bool :=
  let (k,a) := entry i
  if i.val=0 then k == 0 else
  decide (30720 < k ∧ k < 38912) &&
    (decide (i.val < spec.gateEnd) || decide (0 < a ∧ a < spec.gateEnd + spec.inputs))

set_option maxHeartbeats 0 in
theorem table_valid : ∀ i : Index, legal i = true := by
  decide +kernel
#print axioms table_valid

def Run.halt (a : Run) := a.s spec.alarm

abbrev model := spec.model

def cell (i : Index) := model i.val (entry i).1 (entry i).2

theorem label (i : Index) : (cell i).i = i.val :=
  (spec.location i.val (entry i).1 (entry i).2).1

theorem slot (i : Index) : (cell i).slot = (entry i).1 :=
  (spec.location i.val (entry i).1 (entry i).2).2

theorem model_valid (i d f : Nat) (h : if i=0 then d=0 else 30720<d ∧ d<38912) :
    (model i d f).valid := spec.model_valid i d f h

theorem valid (i : Index) : (cell i).valid := by
  apply model_valid
  have h := table_valid i
  unfold legal at h
  split
  · rename_i hi
    simpa [hi] using h
  · rename_i hi
    simp [hi] at h
    exact h.1

theorem model_law (a : Run) (i d f : Nat) : (model i d f).equation a.s :=
  spec.model_law a.laws i d f

def part (a : Run) (i : Index) := (cell i).part a.s (valid i)

theorem input (a : Run) (i : Index) (t : Nat) :
    (part a i).receive t = present a.s t (cell i).inputs :=
  Cell.source _ _ _ a.zero _

theorem output (a : Run) (i : Index) (t : Nat) :
    (part a i).emit t = present a.s t (cell i).outputs :=
  Cell.target _ _ _ a.zero (model_law a _ _ _) _

theorem apart (a : Run) (i j : Index) (h : i ≠ j) :
    Apart (part a i) (part a j) := by
  apply Cell.disjoint
  rw [label,label]
  exact fun e => h (Fin.ext e)

theorem dark (a : Run) (i : Index) (ne : i.val ≠ 1) (t : Nat) :
    front (part a i) t 0 0 = false := by
  apply Cell.dark
  rw [label]
  exact ne

def all (a : Run) := (List.finRange stationCount).map (part a)

theorem no_dup (m : Nat) : (List.finRange m).Pairwise (· ≠ ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ,List.pairwise_cons,List.pairwise_map]
    constructor
    · intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      intro e
      exact Nat.succ_ne_zero j.val (congrArg Fin.val e.symm)
    · exact ih.imp (by
        intro i j ne e
        exact ne (Fin.ext (Nat.succ.inj (congrArg Fin.val e))))

theorem contains (m : Nat) (i : Fin m) : i ∈ List.finRange m := by
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem all_apart (a : Run) : (all a).Pairwise Apart := by
  rw [all,List.pairwise_map]
  exact (no_dup _).imp (fun h => apart a _ _ h)

theorem rest (a : Run) (i : Index) (h : i.val ≠ 0) :
    front (part a i) 0 = draw (pose (cell i).p .eye (gate (cell i).kind).rest) := by
  apply Station.rest_start ((cell i).station a.s)
  · have hi := table_valid i
    simp [legal,h] at hi
    change 256 ≤ (cell i).slot * Trunk.pitch
    rw [slot]
    unfold Trunk.pitch
    omega
  · exact (valid i).1
  · change (cell i).slot * Trunk.pitch % 2 = 0
    unfold Trunk.pitch
    omega

theorem scene (a : Run) (i : Index) (t : Nat) :
    front (part a i) t = ((cell i).station a.s).startAt t := rfl

theorem detect (a : Run) :
    (∃ t, front (part a 1) t 0 0 = true) ↔ ∃ q, a.halt q = true := by
  let n := (cell 1).station a.s
  have p : n.p = observeOrigin := centered 1
  have lo : 256 ≤ (cell 1).d := by decide +kernel
  have obs := n.detector (by rfl) (fun q => a.zero q) lo
  have loc : n.sample = (0,0) := by unfold Station.sample; rw [p]; rfl
  rw [loc] at obs
  have receiver : n.a = a.halt := rfl
  rw [receiver] at obs
  simp only [scene]
  exact obs

#print axioms valid
#print axioms input
#print axioms output
#print axioms all_apart
#print axioms rest
#print axioms detect
end CA.Gate.Node.Row
