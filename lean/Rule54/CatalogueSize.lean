import Strip54

namespace CA.Weak

/-- Take the smaller member of each exchange pair, including fixed points. -/
def catalogue := List.range 4096
def exchange (n : Nat) := (Rule.ofNat n).exch.number
def classes := catalogue.filter (fun n => n ≤ exchange n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem catalogue_size :
    classes.length = 2080 ∧
    (catalogue.filter (fun n => n == exchange n)).length = 64 ∧
    ∀ n ∈ catalogue, (Rule.ofNat n).number = n ∧ exchange n < 4096 ∧
      exchange (exchange n) = n := by decide +kernel

theorem representative_mem {n : Nat} (h : n < 4096) :
    Strip54.representative n ∈ classes := by
  obtain ⟨_,lt,inv⟩ := catalogue_size.2.2 n (List.mem_range.mpr h)
  change min n (exchange n) ∈ classes
  simp only [classes,catalogue,List.mem_filter,List.mem_range,decide_eq_true_eq]
  by_cases hn : n ≤ exchange n
  · rw [Nat.min_eq_left hn]
    exact ⟨h,hn⟩
  · rw [Nat.min_eq_right (show exchange n ≤ n by omega),inv]
    exact ⟨lt,by omega⟩

end CA.Weak
