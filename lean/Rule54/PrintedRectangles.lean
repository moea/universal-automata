import AlarmRectangles

namespace CA.Weak.Rectangles

/-- Every printed record has a valid tile and covers a cell. At each
coordinate exactly one record supplies the specified colour. -/
structure ValidPartition (rs : List Rectangle) (c : Config Bool) : Prop where
  represents : Represents rs c
  nonempty : ∀ r ∈ rs, ∃ x y : Int, r.covers x y = true

namespace Strip
open Rule54Lean SourceMachine AlarmMachine InstanceBinary

theorem partition (w : Nat) (ψ : Cell → Int → Int → Bool) (hw : 0 < w) (t : Tape) :
    ValidPartition (rectangles w ψ t) (enc w ψ (Alarm.seed blank (row 0 0 t))) := by
  have wp : (0 : Int) < w := by omega
  have between : west w t < east w t := Int.mul_lt_mul_of_pos_right (by omega) wp
  refine ⟨represents w ψ hw t, ?_⟩
  intro r hr
  simp only [rectangles, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, -1, by simp [Rectangle.covers, Option.all]⟩
  · exact ⟨0, w, by simp [Rectangle.covers, Option.all]⟩
  · exact ⟨west w t - 1, 0, by simp [Rectangle.covers, Option.all, hw]; omega⟩
  · exact ⟨east w t, 0, by simp [Rectangle.covers, Option.all, hw]⟩
  · exact ⟨west w t, 0, by simp [Rectangle.covers, Option.all, hw, between]⟩

end Strip
end CA.Weak.Rectangles
