import GateAisle
import HTable
/-! All clipped trips avoid the loader columns
for every train, for arbitrary wire data and an unbounded run. -/
namespace CA.Gate.Node.Guard.Launch
open Fabric Fabric.Path Fabric.Path.Table
set_option maxRecDepth 24000
set_option maxHeartbeats 0
theorem checked0 : piece0.all clear = true := by decide +kernel
theorem checked1 : piece1.all clear = true := by decide +kernel
theorem checked2 : piece2.all clear = true := by decide +kernel
theorem checked3 : piece3.all clear = true := by decide +kernel
theorem checked4 : piece4.all clear = true := by decide +kernel
theorem checked5 : piece5.all clear = true := by decide +kernel
theorem checked6 : piece6.all clear = true := by decide +kernel
theorem checked7 : piece7.all clear = true := by decide +kernel
theorem checked8 : piece8.all clear = true := by decide +kernel
theorem checked9 : piece9.all clear = true := by decide +kernel
theorem checked10 : piece10.all clear = true := by decide +kernel
theorem checked11 : piece11.all clear = true := by decide +kernel
theorem checked12 : piece12.all clear = true := by decide +kernel
theorem checked13 : piece13.all clear = true := by decide +kernel
theorem checked14 : piece14.all clear = true := by decide +kernel
theorem checked15 : piece15.all clear = true := by decide +kernel
theorem checked16 : piece16.all clear = true := by decide +kernel
theorem checked17 : piece17.all clear = true := by decide +kernel
theorem checked18 : piece18.all clear = true := by decide +kernel
theorem checked19 : piece19.all clear = true := by decide +kernel
theorem checked20 : piece20.all clear = true := by decide +kernel
theorem checked21 : piece21.all clear = true := by decide +kernel
theorem checked22 : piece22.all clear = true := by decide +kernel
theorem checked23 : piece23.all clear = true := by decide +kernel
theorem checked24 : piece24.all clear = true := by decide +kernel
theorem checked25 : piece25.all clear = true := by decide +kernel
theorem checked26 : piece26.all clear = true := by decide +kernel
theorem checked27 : piece27.all clear = true := by decide +kernel
theorem checked28 : piece28.all clear = true := by decide +kernel
theorem checked29 : piece29.all clear = true := by decide +kernel
theorem checked30 : piece30.all clear = true := by decide +kernel
theorem checked31 : piece31.all clear = true := by decide +kernel
theorem checked32 : piece32.all clear = true := by decide +kernel
theorem checked33 : piece33.all clear = true := by decide +kernel
theorem checked34 : piece34.all clear = true := by decide +kernel
theorem checked35 : piece35.all clear = true := by decide +kernel
theorem checked36 : piece36.all clear = true := by decide +kernel
theorem checked37 : piece37.all clear = true := by decide +kernel
theorem checked38 : piece38.all clear = true := by decide +kernel
theorem checked39 : piece39.all clear = true := by decide +kernel
theorem checked40 : piece40.all clear = true := by decide +kernel
theorem checked41 : piece41.all clear = true := by decide +kernel
theorem checked42 : piece42.all clear = true := by decide +kernel
theorem checked43 : piece43.all clear = true := by decide +kernel
theorem checked44 : piece44.all clear = true := by decide +kernel
theorem checked45 : piece45.all clear = true := by decide +kernel
theorem checked46 : piece46.all clear = true := by decide +kernel
theorem checked47 : piece47.all clear = true := by decide +kernel
theorem checked48 : piece48.all clear = true := by decide +kernel
theorem checked49 : piece49.all clear = true := by decide +kernel
theorem checked50 : piece50.all clear = true := by decide +kernel
theorem checked51 : piece51.all clear = true := by decide +kernel
theorem checked52 : piece52.all clear = true := by decide +kernel
theorem checked53 : piece53.all clear = true := by decide +kernel
theorem checked54 : piece54.all clear = true := by decide +kernel
theorem checked55 : piece55.all clear = true := by decide +kernel
theorem checked56 : piece56.all clear = true := by decide +kernel
theorem checked57 : piece57.all clear = true := by decide +kernel
theorem checked58 : piece58.all clear = true := by decide +kernel
theorem checked59 : piece59.all clear = true := by decide +kernel
theorem checked60 : piece60.all clear = true := by decide +kernel
theorem checked61 : piece61.all clear = true := by decide +kernel
theorem checked62 : piece62.all clear = true := by decide +kernel
theorem checked63 : piece63.all clear = true := by decide +kernel
theorem checked64 : piece64.all clear = true := by decide +kernel
theorem checked65 : piece65.all clear = true := by decide +kernel

theorem drawing (s : Span) (h : s ∈ Table.rows) : clear s = true := by
  obtain ⟨w,hw,h⟩ := List.mem_flatten.mp h
  suffices w.all clear = true from List.all_eq_true.mp this s h
  simp only [Table.pieces,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|hw
  · exact checked0
  rcases hw with rfl|hw
  · exact checked1
  rcases hw with rfl|hw
  · exact checked2
  rcases hw with rfl|hw
  · exact checked3
  rcases hw with rfl|hw
  · exact checked4
  rcases hw with rfl|hw
  · exact checked5
  rcases hw with rfl|hw
  · exact checked6
  rcases hw with rfl|hw
  · exact checked7
  rcases hw with rfl|hw
  · exact checked8
  rcases hw with rfl|hw
  · exact checked9
  rcases hw with rfl|hw
  · exact checked10
  rcases hw with rfl|hw
  · exact checked11
  rcases hw with rfl|hw
  · exact checked12
  rcases hw with rfl|hw
  · exact checked13
  rcases hw with rfl|hw
  · exact checked14
  rcases hw with rfl|hw
  · exact checked15
  rcases hw with rfl|hw
  · exact checked16
  rcases hw with rfl|hw
  · exact checked17
  rcases hw with rfl|hw
  · exact checked18
  rcases hw with rfl|hw
  · exact checked19
  rcases hw with rfl|hw
  · exact checked20
  rcases hw with rfl|hw
  · exact checked21
  rcases hw with rfl|hw
  · exact checked22
  rcases hw with rfl|hw
  · exact checked23
  rcases hw with rfl|hw
  · exact checked24
  rcases hw with rfl|hw
  · exact checked25
  rcases hw with rfl|hw
  · exact checked26
  rcases hw with rfl|hw
  · exact checked27
  rcases hw with rfl|hw
  · exact checked28
  rcases hw with rfl|hw
  · exact checked29
  rcases hw with rfl|hw
  · exact checked30
  rcases hw with rfl|hw
  · exact checked31
  rcases hw with rfl|hw
  · exact checked32
  rcases hw with rfl|hw
  · exact checked33
  rcases hw with rfl|hw
  · exact checked34
  rcases hw with rfl|hw
  · exact checked35
  rcases hw with rfl|hw
  · exact checked36
  rcases hw with rfl|hw
  · exact checked37
  rcases hw with rfl|hw
  · exact checked38
  rcases hw with rfl|hw
  · exact checked39
  rcases hw with rfl|hw
  · exact checked40
  rcases hw with rfl|hw
  · exact checked41
  rcases hw with rfl|hw
  · exact checked42
  rcases hw with rfl|hw
  · exact checked43
  rcases hw with rfl|hw
  · exact checked44
  rcases hw with rfl|hw
  · exact checked45
  rcases hw with rfl|hw
  · exact checked46
  rcases hw with rfl|hw
  · exact checked47
  rcases hw with rfl|hw
  · exact checked48
  rcases hw with rfl|hw
  · exact checked49
  rcases hw with rfl|hw
  · exact checked50
  rcases hw with rfl|hw
  · exact checked51
  rcases hw with rfl|hw
  · exact checked52
  rcases hw with rfl|hw
  · exact checked53
  rcases hw with rfl|hw
  · exact checked54
  rcases hw with rfl|hw
  · exact checked55
  rcases hw with rfl|hw
  · exact checked56
  rcases hw with rfl|hw
  · exact checked57
  rcases hw with rfl|hw
  · exact checked58
  rcases hw with rfl|hw
  · exact checked59
  rcases hw with rfl|hw
  · exact checked60
  rcases hw with rfl|hw
  · exact checked61
  rcases hw with rfl|hw
  · exact checked62
  rcases hw with rfl|hw
  · exact checked63
  rcases hw with rfl|hw
  · exact checked64
  rw [hw]; exact checked65

theorem complete (s : Span) (h : s ∈ Table.rows) (bits : Nat → Bool)
    (v : Trip) (hv : v ∈ s.trips (Table.checked s h) bits) :
    ∀ j b, Apart (Guard.load j b) v.part := ready s _ (drawing s h) bits v hv

#print axioms drawing
#print axioms complete
end CA.Gate.Node.Guard.Launch
