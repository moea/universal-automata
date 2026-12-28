import Host
import PortGuard
import HSignalChain

/-! Check every compiled trip against all nine memory components
after translating them into their positions on the board. -/
namespace CA.Echo.Port.Cross.Layout.Guard
open CA.Fabric CA.Fabric.Path CA.Fabric.Path.Table
set_option maxRecDepth 28000
set_option maxHeartbeats 0
theorem piece_ok0 : piece0.all pass = true := by decide +kernel
theorem piece_ok1 : piece1.all pass = true := by decide +kernel
theorem piece_ok2 : piece2.all pass = true := by decide +kernel
theorem piece_ok3 : piece3.all pass = true := by decide +kernel
theorem piece_ok4 : piece4.all pass = true := by decide +kernel
theorem piece_ok5 : piece5.all pass = true := by decide +kernel
theorem piece_ok6 : piece6.all pass = true := by decide +kernel
theorem piece_ok7 : piece7.all pass = true := by decide +kernel
theorem piece_ok8 : piece8.all pass = true := by decide +kernel
theorem piece_ok9 : piece9.all pass = true := by decide +kernel
theorem piece_ok10 : piece10.all pass = true := by decide +kernel
theorem piece_ok11 : piece11.all pass = true := by decide +kernel
theorem piece_ok12 : piece12.all pass = true := by decide +kernel
theorem piece_ok13 : piece13.all pass = true := by decide +kernel
theorem piece_ok14 : piece14.all pass = true := by decide +kernel
theorem piece_ok15 : piece15.all pass = true := by decide +kernel
theorem piece_ok16 : piece16.all pass = true := by decide +kernel
theorem piece_ok17 : piece17.all pass = true := by decide +kernel
theorem piece_ok18 : piece18.all pass = true := by decide +kernel
theorem piece_ok19 : piece19.all pass = true := by decide +kernel
theorem piece_ok20 : piece20.all pass = true := by decide +kernel
theorem piece_ok21 : piece21.all pass = true := by decide +kernel
theorem piece_ok22 : piece22.all pass = true := by decide +kernel
theorem piece_ok23 : piece23.all pass = true := by decide +kernel
theorem piece_ok24 : piece24.all pass = true := by decide +kernel
theorem piece_ok25 : piece25.all pass = true := by decide +kernel
theorem piece_ok26 : piece26.all pass = true := by decide +kernel
theorem piece_ok27 : piece27.all pass = true := by decide +kernel
theorem piece_ok28 : piece28.all pass = true := by decide +kernel
theorem piece_ok29 : piece29.all pass = true := by decide +kernel
theorem piece_ok30 : piece30.all pass = true := by decide +kernel
theorem piece_ok31 : piece31.all pass = true := by decide +kernel
theorem piece_ok32 : piece32.all pass = true := by decide +kernel
theorem piece_ok33 : piece33.all pass = true := by decide +kernel
theorem piece_ok34 : piece34.all pass = true := by decide +kernel
theorem piece_ok35 : piece35.all pass = true := by decide +kernel
theorem piece_ok36 : piece36.all pass = true := by decide +kernel
theorem piece_ok37 : piece37.all pass = true := by decide +kernel
theorem piece_ok38 : piece38.all pass = true := by decide +kernel
theorem piece_ok39 : piece39.all pass = true := by decide +kernel
theorem piece_ok40 : piece40.all pass = true := by decide +kernel
theorem piece_ok41 : piece41.all pass = true := by decide +kernel
theorem piece_ok42 : piece42.all pass = true := by decide +kernel
theorem piece_ok43 : piece43.all pass = true := by decide +kernel
theorem piece_ok44 : piece44.all pass = true := by decide +kernel
theorem piece_ok45 : piece45.all pass = true := by decide +kernel
theorem piece_ok46 : piece46.all pass = true := by decide +kernel
theorem piece_ok47 : piece47.all pass = true := by decide +kernel
theorem piece_ok48 : piece48.all pass = true := by decide +kernel
theorem piece_ok49 : piece49.all pass = true := by decide +kernel
theorem piece_ok50 : piece50.all pass = true := by decide +kernel
theorem piece_ok51 : piece51.all pass = true := by decide +kernel
theorem piece_ok52 : piece52.all pass = true := by decide +kernel
theorem piece_ok53 : piece53.all pass = true := by decide +kernel
theorem piece_ok54 : piece54.all pass = true := by decide +kernel
theorem piece_ok55 : piece55.all pass = true := by decide +kernel
theorem piece_ok56 : piece56.all pass = true := by decide +kernel
theorem piece_ok57 : piece57.all pass = true := by decide +kernel
theorem piece_ok58 : piece58.all pass = true := by decide +kernel
theorem piece_ok59 : piece59.all pass = true := by decide +kernel
theorem piece_ok60 : piece60.all pass = true := by decide +kernel
theorem piece_ok61 : piece61.all pass = true := by decide +kernel
theorem piece_ok62 : piece62.all pass = true := by decide +kernel
theorem piece_ok63 : piece63.all pass = true := by decide +kernel
theorem piece_ok64 : piece64.all pass = true := by decide +kernel
theorem piece_ok65 : piece65.all pass = true := by decide +kernel

theorem drawing (s : Span) (h : s ∈ Table.rows) : pass s = true := by
  obtain ⟨w,hw,h⟩ := List.mem_flatten.mp h
  suffices w.all pass = true from List.all_eq_true.mp this s h
  simp only [Table.pieces,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|hw
  · exact piece_ok0
  rcases hw with rfl|hw
  · exact piece_ok1
  rcases hw with rfl|hw
  · exact piece_ok2
  rcases hw with rfl|hw
  · exact piece_ok3
  rcases hw with rfl|hw
  · exact piece_ok4
  rcases hw with rfl|hw
  · exact piece_ok5
  rcases hw with rfl|hw
  · exact piece_ok6
  rcases hw with rfl|hw
  · exact piece_ok7
  rcases hw with rfl|hw
  · exact piece_ok8
  rcases hw with rfl|hw
  · exact piece_ok9
  rcases hw with rfl|hw
  · exact piece_ok10
  rcases hw with rfl|hw
  · exact piece_ok11
  rcases hw with rfl|hw
  · exact piece_ok12
  rcases hw with rfl|hw
  · exact piece_ok13
  rcases hw with rfl|hw
  · exact piece_ok14
  rcases hw with rfl|hw
  · exact piece_ok15
  rcases hw with rfl|hw
  · exact piece_ok16
  rcases hw with rfl|hw
  · exact piece_ok17
  rcases hw with rfl|hw
  · exact piece_ok18
  rcases hw with rfl|hw
  · exact piece_ok19
  rcases hw with rfl|hw
  · exact piece_ok20
  rcases hw with rfl|hw
  · exact piece_ok21
  rcases hw with rfl|hw
  · exact piece_ok22
  rcases hw with rfl|hw
  · exact piece_ok23
  rcases hw with rfl|hw
  · exact piece_ok24
  rcases hw with rfl|hw
  · exact piece_ok25
  rcases hw with rfl|hw
  · exact piece_ok26
  rcases hw with rfl|hw
  · exact piece_ok27
  rcases hw with rfl|hw
  · exact piece_ok28
  rcases hw with rfl|hw
  · exact piece_ok29
  rcases hw with rfl|hw
  · exact piece_ok30
  rcases hw with rfl|hw
  · exact piece_ok31
  rcases hw with rfl|hw
  · exact piece_ok32
  rcases hw with rfl|hw
  · exact piece_ok33
  rcases hw with rfl|hw
  · exact piece_ok34
  rcases hw with rfl|hw
  · exact piece_ok35
  rcases hw with rfl|hw
  · exact piece_ok36
  rcases hw with rfl|hw
  · exact piece_ok37
  rcases hw with rfl|hw
  · exact piece_ok38
  rcases hw with rfl|hw
  · exact piece_ok39
  rcases hw with rfl|hw
  · exact piece_ok40
  rcases hw with rfl|hw
  · exact piece_ok41
  rcases hw with rfl|hw
  · exact piece_ok42
  rcases hw with rfl|hw
  · exact piece_ok43
  rcases hw with rfl|hw
  · exact piece_ok44
  rcases hw with rfl|hw
  · exact piece_ok45
  rcases hw with rfl|hw
  · exact piece_ok46
  rcases hw with rfl|hw
  · exact piece_ok47
  rcases hw with rfl|hw
  · exact piece_ok48
  rcases hw with rfl|hw
  · exact piece_ok49
  rcases hw with rfl|hw
  · exact piece_ok50
  rcases hw with rfl|hw
  · exact piece_ok51
  rcases hw with rfl|hw
  · exact piece_ok52
  rcases hw with rfl|hw
  · exact piece_ok53
  rcases hw with rfl|hw
  · exact piece_ok54
  rcases hw with rfl|hw
  · exact piece_ok55
  rcases hw with rfl|hw
  · exact piece_ok56
  rcases hw with rfl|hw
  · exact piece_ok57
  rcases hw with rfl|hw
  · exact piece_ok58
  rcases hw with rfl|hw
  · exact piece_ok59
  rcases hw with rfl|hw
  · exact piece_ok60
  rcases hw with rfl|hw
  · exact piece_ok61
  rcases hw with rfl|hw
  · exact piece_ok62
  rcases hw with rfl|hw
  · exact piece_ok63
  rcases hw with rfl|hw
  · exact piece_ok64
  rw [hw]; exact piece_ok65

theorem complete (s : Gate.Node.Streams) (v : Trip) (hv : v ∈ network s)
    (d : Traffic) (i : Fin 9) :
    Apart (moved (Gate.Node.translate 1) d i hostRule (by decide)) v.part := by
  obtain ⟨⟨a,ha⟩,_,inside⟩ := List.mem_flatMap.mp hv
  exact safe a (Table.checked a ha) (drawing a ha) (s a.id) v inside d i

#print axioms drawing
#print axioms complete
end CA.Echo.Port.Cross.Layout.Guard
