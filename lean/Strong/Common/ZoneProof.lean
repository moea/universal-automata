import ZonePiece0
import ZonePiece1
import ZonePiece2
import ZonePiece3
import ZonePiece4
import ZonePiece5
import ZonePiece6
import ZonePiece7
import ZonePiece8
import ZonePiece9
import ZonePiece10
import ZonePiece11
import ZonePiece12
import ZonePiece13
import ZonePiece14
import ZonePiece15
import ZonePiece16
import ZonePiece17
import ZonePiece18
import ZonePiece19
import ZonePiece20
import ZonePiece21
namespace CA.Fabric.Path.Zones
open Table
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem safe (s : Span) (h : s ∈ Table.rows) : check owner atlas s=true := by
  obtain ⟨w,hw,h⟩ := List.mem_flatten.mp h
  suffices w.all (check owner atlas) = true from List.all_eq_true.mp this s h
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|hw
  · exact verified0
  rcases hw with rfl|hw
  · exact verified1
  rcases hw with rfl|hw
  · exact verified2
  rcases hw with rfl|hw
  · exact verified3
  rcases hw with rfl|hw
  · exact verified4
  rcases hw with rfl|hw
  · exact verified5
  rcases hw with rfl|hw
  · exact verified6
  rcases hw with rfl|hw
  · exact verified7
  rcases hw with rfl|hw
  · exact verified8
  rcases hw with rfl|hw
  · exact verified9
  rcases hw with rfl|hw
  · exact verified10
  rcases hw with rfl|hw
  · exact verified11
  rcases hw with rfl|hw
  · exact verified12
  rcases hw with rfl|hw
  · exact verified13
  rcases hw with rfl|hw
  · exact verified14
  rcases hw with rfl|hw
  · exact verified15
  rcases hw with rfl|hw
  · exact verified16
  rcases hw with rfl|hw
  · exact verified17
  rcases hw with rfl|hw
  · exact verified18
  rcases hw with rfl|hw
  · exact verified19
  rcases hw with rfl|hw
  · exact verified20
  rcases hw with rfl|hw
  · exact verified21
  rcases hw with rfl|hw
  · exact verified22
  rcases hw with rfl|hw
  · exact verified23
  rcases hw with rfl|hw
  · exact verified24
  rcases hw with rfl|hw
  · exact verified25
  rcases hw with rfl|hw
  · exact verified26
  rcases hw with rfl|hw
  · exact verified27
  rcases hw with rfl|hw
  · exact verified28
  rcases hw with rfl|hw
  · exact verified29
  rcases hw with rfl|hw
  · exact verified30
  rcases hw with rfl|hw
  · exact verified31
  rcases hw with rfl|hw
  · exact verified32
  rcases hw with rfl|hw
  · exact verified33
  rcases hw with rfl|hw
  · exact verified34
  rcases hw with rfl|hw
  · exact verified35
  rcases hw with rfl|hw
  · exact verified36
  rcases hw with rfl|hw
  · exact verified37
  rcases hw with rfl|hw
  · exact verified38
  rcases hw with rfl|hw
  · exact verified39
  rcases hw with rfl|hw
  · exact verified40
  rcases hw with rfl|hw
  · exact verified41
  rcases hw with rfl|hw
  · exact verified42
  rcases hw with rfl|hw
  · exact verified43
  rcases hw with rfl|hw
  · exact verified44
  rcases hw with rfl|hw
  · exact verified45
  rcases hw with rfl|hw
  · exact verified46
  rcases hw with rfl|hw
  · exact verified47
  rcases hw with rfl|hw
  · exact verified48
  rcases hw with rfl|hw
  · exact verified49
  rcases hw with rfl|hw
  · exact verified50
  rcases hw with rfl|hw
  · exact verified51
  rcases hw with rfl|hw
  · exact verified52
  rcases hw with rfl|hw
  · exact verified53
  rcases hw with rfl|hw
  · exact verified54
  rcases hw with rfl|hw
  · exact verified55
  rcases hw with rfl|hw
  · exact verified56
  rcases hw with rfl|hw
  · exact verified57
  rcases hw with rfl|hw
  · exact verified58
  rcases hw with rfl|hw
  · exact verified59
  rcases hw with rfl|hw
  · exact verified60
  rcases hw with rfl|hw
  · exact verified61
  rcases hw with rfl|hw
  · exact verified62
  rcases hw with rfl|hw
  · exact verified63
  rcases hw with rfl|hw
  · exact verified64
  rw [hw]; exact verified65

theorem distinct (x y : Span) (hx : x ∈ Table.rows) (hy : y ∈ Table.rows) (ne : x.bus ≠ y.bus)
    (f g : Nat → Bool) (a : Trip) (ha : a ∈ x.trips (Table.checked x hx) f)
    (b : Trip) (hb : b ∈ y.trips (Table.checked y hy) g) : Apart a.part b.part :=
  Zones.checked (safe _ hx) (safe _ hy) ne f g _ _ a ha b hb

#print axioms safe
#print axioms distinct
end CA.Fabric.Path.Zones
