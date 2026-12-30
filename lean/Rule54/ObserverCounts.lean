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

/-- Classes, numbered rules, then the two counts with a fixed exterior. -/
def totals (k : Nat) : Nat × Nat × Nat × Nat :=
  let xs := (sizes.filter fun z => z.2 ≤ k).map Prod.fst
  let ys := xs.filter Counts.bandStarts.contains
  (xs.length,(withExchanges xs).length,ys.length,(withExchanges ys).length)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem unique : (sizes.map fun z => Strip54.representative z.1).Nodup := by decide +kernel

theorem cumulative : [4,8,9,10,11,12].map totals =
    [(13,26,13,26), (256,507,35,66), (276,539,48,84),
     (329,642,81,150), (334,648,81,150), (335,650,82,152)] := by decide +kernel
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
