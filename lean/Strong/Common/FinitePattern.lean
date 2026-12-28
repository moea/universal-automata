import GateBounds

/-! An explicit, if very expensive, enumeration of the finite pattern.
This avoids any implicit selection of a support from an existence proof. -/
namespace CA.Gate.Pattern

def axis (r : Nat) : List Int :=
  (List.range (2*r+1)).map (fun n : Nat => (n:Int)-r)

def collect (r : Nat) (p : Scene) : Sites :=
  ((axis r).flatMap fun x => (axis r).map (fun y => (x,y))).filter (fun xy => p xy.1 xy.2)

theorem within (r : Nat) (z : Int) (h : z.natAbs ≤ r) : z ∈ axis r := by
  rw [axis,List.mem_map]
  exact ⟨(z+r).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem exact_pattern (r : Nat) (p : Scene)
    (blank : ∀ x y, r<dist x y → p x y=false) : draw (collect r p) = p := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [draw,decide_eq_true_eq,collect,List.mem_filter]
  constructor
  · exact fun h => h.2
  intro lit
  have close : x.natAbs+y.natAbs≤r := Nat.le_of_not_lt
    (fun h => by have k := blank x y h; rw [lit] at k; contradiction)
  exact ⟨List.mem_flatMap.mpr ⟨x,within _ _ (by omega),
    List.mem_map.mpr ⟨y,within _ _ (by omega),rfl⟩⟩,lit⟩

#print axioms exact_pattern
end CA.Gate.Pattern
