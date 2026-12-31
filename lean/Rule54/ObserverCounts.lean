import CircuitSquare
import SparseCatalogue

/-! Cumulative bounds for the unrestricted sparse observers.
Lengths count the sites of the chosen tests, with no minimality claim.
The fixed-exterior column restricts these same witnesses to the 82 classes. -/
namespace CA.Weak.ObserverCounts
open Detector

def sizes : List (Nat × Nat) :=
  allIntrinsic.map (fun n => (n,4)) ++ Occurrence.Sparse.sizes ++
    rulesD.map (fun n => (n,CircuitOccurrence.probeBudget n))

def atMost (k : Nat) : List Nat :=
  (sizes.filter fun z => z.2 ≤ k).map Prod.fst

/-- Classes, numbered rules, then the two counts with a fixed exterior. -/
def totals (k : Nat) : Nat × Nat × Nat × Nat :=
  let xs := atMost k
  let ys := xs.filter Counts.bandStarts.contains
  (xs.length,(withExchanges xs).length,ys.length,(withExchanges ys).length)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem unique : (sizes.map fun z => Strip54.representative z.1).Nodup := by decide +kernel

theorem cumulative : [4,8,9,10,11,12].map totals =
    [(13,26,13,26), (256,507,35,66), (279,543,48,84),
     (334,648,81,150), (334,648,81,150), (335,650,82,152)] := by decide +kernel

/-- The only listed test above ten sites is the stripe (Wolfram 131/1775).
These are the sizes of our witnesses, with no claim of minimality. -/
theorem above_ten :
    (sizes.filter fun z => 10 < z.2) = [(81,12)] ∧ withExchanges [81] = [81,1887] := by
  decide +kernel

/-- Wolfram 231, 1816 and 3864 use nine sites, 909 and 3186 use ten. -/
theorem shortened :
    ∀ p ∈ [(599,9),(1448,9),(3496,9),(315,10),(3780,10)], p ∈ Occurrence.Sparse.sizes := by
  decide +kernel

theorem ten_counts :
    (atMost 10).length = 334 ∧ ((atMost 10).map Strip54.representative).Nodup ∧
    (withExchanges (atMost 10)).length = 648 ∧ (withExchanges (atMost 10)).Nodup := by
  decide +kernel
end

theorem nodup : (sizes.map Prod.fst).Nodup := by
  unfold List.Nodup
  apply List.pairwise_map.mpr
  exact (List.pairwise_map.mp unique).imp fun ne e => ne (congrArg Strip54.representative e)

theorem mem {n k : Nat} (h : (n,k) ∈ sizes) : n ∈ allRules ∧ 4 ≤ k ∧ k ≤ 12 := by
  simp only [sizes,List.mem_append,List.mem_map,Prod.mk.injEq] at h
  simp only [allRules,List.mem_append]
  rcases h with (⟨n,hn,rfl,rfl⟩ | h) | ⟨n,hn,rfl,rfl⟩
  · exact ⟨.inl (.inl hn),by decide⟩
  · obtain ⟨hn,lo,hi⟩ := Occurrence.Sparse.histogram.2.2.1 _ h
    exact ⟨.inl (.inr hn),by dsimp at lo hi; omega⟩
  · exact ⟨.inr hn,by unfold CircuitOccurrence.probeBudget; split <;> decide⟩

theorem witness {n k : Nat} (h : n ∈ atMost k) : ∃ j ≤ k, (n,j) ∈ sizes := by
  obtain ⟨⟨_,j⟩,entry,rfl⟩ := List.mem_map.mp h
  obtain ⟨listed,le⟩ := List.mem_filter.mp entry
  exact ⟨j,of_decide_eq_true le,listed⟩

theorem single {n i j : Nat} (a : (n,i) ∈ sizes) (b : (n,j) ∈ sizes) : i = j := by
  have h := nodup
  generalize sizes = xs at a b h
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp a with rfl | ma <;> rcases List.mem_cons.mp b with e | mb
    · exact (Prod.mk.inj e).2.symm
    · exact (h.1 (List.mem_map_of_mem (a:=(n,j)) mb)).elim
    · subst z
      exact (h.1 (List.mem_map_of_mem (a:=(n,i)) ma)).elim
    · exact ih ma mb h.2

end CA.Weak.ObserverCounts
