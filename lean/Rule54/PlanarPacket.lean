import LogspacePrinter

/-! Exact lengths of the self-delimiting fields shared by the printers. -/
namespace Detector.Loader

theorem field_length (a : List Bool) : (field a).length = 2*a.length+1 := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    change (false :: b :: field a).length = _
    rw [List.length_cons, List.length_cons, ih, List.length_cons]
    omega

theorem packet_length (a b c : List Bool) :
    (packet (a,b,c)).length = 2*(a.length+b.length+c.length)+3 := by
  simp only [packet, List.length_append, field_length]
  omega

end Detector.Loader
