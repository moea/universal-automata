import SerialFinal

/-! Geometry of the unmodified serial reference layers, in terminal
coordinates. Only the incoming trains and the permanent memory line
can escape a fixed diamond. Their sites have the same checkerboard colour. -/
namespace CA.SerialLine.Planar
open Gate Gate.Assembly Gate.Node Gate.Node.System Fabric Fabric.Path
open Echo.Port.Cross.Layout (Traffic moved height translated_bound footprint possible routes)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- Each compiled instruction stays inside its own fixed guard box.
Take the maximum along a route without specializing the bit stream. -/
private theorem route_bound (a : Anchor) (cs : List Code) :
    ∃ R : Int, ∀ bits r (h : admissible r cs = true) (v : Trip),
      v ∈ compile a bits r cs h → ∀ t x y, front v.part t x y = true →
      Close R (0,0) (x,y) := by
  induction cs generalizing a with
  | nil => exact ⟨0,by simp [compile]⟩
  | cons c cs ih =>
    obtain ⟨R,tail⟩ := ih (advance a c)
    let w := Guard.region a c
    refine ⟨max R (max (max (-w.l) w.r) (max (-w.b) w.t)),?_⟩
    intro bits r h v hv t x y lit
    rw [compile,List.mem_cons] at hv
    rcases hv with rfl|hv
    · have box : w.has (x,y) := Guard.within _ _ _ _ _ _ lit
      simp only [Guard.Box.has,Close] at box ⊢
      omega
    · have box := tail _ _ _ _ hv t x y lit
      simp only [Close] at box ⊢
      omega

private theorem span_bound (ss : List Span) :
    ∃ R : Int, ∀ a ∈ ss, ∀ bits (h : a.check = true) (v : Trip),
      v ∈ a.trips h bits → ∀ t x y, front v.part t x y = true →
      Close R (0,0) (x,y) := by
  induction ss with
  | nil => exact ⟨0,by simp⟩
  | cons a ss ih =>
    obtain ⟨R,tail⟩ := ih
    obtain ⟨S,head⟩ := route_bound a.start a.code
    refine ⟨max R S,?_⟩
    intro b hb bits h v hv t x y lit
    rcases List.mem_cons.mp hb with rfl|hb
    · have box := head bits 0 _ v hv t x y lit
      simp only [Close] at box ⊢
      omega
    · have box := tail b hb bits h v hv t x y lit
      simp only [Close] at box ⊢
      omega

/-- The H offsets and the loader anchors both have odd coordinate sum. -/
private theorem loader_bound (j : SerialLoader.Index) (w : Loader.Train)
    (t : Nat) (x y : Int) (lit : front (Guard.load j w) t x y = true) :
    -(2^176) ≤ x+y ∧ x+y ≤ 2^176 ∧ (x+y)%2 = 0 := by
  unfold Guard.load at lit
  have range := SerialLoader.extent _ _ _ _ _ _ _ _ lit
  rw [Loader.front,Loader.body,components] at lit
  obtain ⟨k,_,hit⟩ := lit
  unfold Loader.waiting at hit
  split at hit
  · have mem : (x,y) ∈ Gate.packet (Loader.launch (SerialLoader.anchor (translate 1) j) k t)
        .Y (w.bits k) := of_decide_eq_true hit
    cases e : w.bits k with
    | false => simp [Gate.packet,onBit,e] at mem
    | true =>
      simp only [Gate.packet,onBit,e,ite_true,pose,List.mem_map] at mem
      obtain ⟨p,hp,eq⟩ := mem
      have odd : ∀ p ∈ H, (p.1-p.2)%2 = 1 := by decide
      have := odd p hp
      simp only [Loader.launch,alongLine,SerialLoader.anchor,SerialLoader.column,
        translate,position,S,Frame.act,Prod.mk.injEq] at eq range
      omega
  · contradiction

/-- Off the permanent line, even the crossing flights have bounded
longitudinal coordinate. The permanent line itself has even x-y. -/
private theorem memory_bound (d : Traffic) (i : Echo.Port.Cross.Layout.Index)
    (t : Nat) (x y : Int) (lit : front (moved (translate 1) d i hostRule (by decide)) t x y = true) :
    -(2^176) ≤ x-y ∧ x-y ≤ 2^176 ∧
      (y < -(2^176) ∨ 2^176 < y → (x+y)%2 = 0) := by
  have range := translated_bound _ _ _ _ _ _ _ _ lit
  rw [moved,Relocate.front_at] at lit
  unfold Relocate.image shift at lit
  have loc := footprint _ _ _ _ _ _ _ lit
  simp only [translate,position,S,height] at range loc
  refine ⟨by omega,by omega,?_⟩
  intro far
  rcases loc with line|cross
  · omega
  unfold possible at cross
  split at cross
  · omega
  · obtain ⟨p,hp,_,low,high⟩ := cross
    have cols : ∀ p ∈ routes i, -(2^150) ≤ p.col ∧ p.col ≤ 2^150 := by
      unfold routes
      decide +kernel
    have := cols p hp
    omega

/-- Uniform in the reference streams, memory traffic, two finite input
trains and time. Coordinates precede the final translation by -aim. -/
theorem reference_support : ∃ B : Int, 100 ≤ B ∧
    ∀ (a : Row.Run) (d : Traffic) (w : Fin 2 → Loader.Train)
      (t : Nat) (x y : Int), AnyTick.old a d w t x y = true →
      ((-B ≤ x+y ∧ x+y ≤ B) ∨ (-B ≤ x-y ∧ x-y ≤ B)) ∧
        (y < -B ∨ B < y → (x+y)%2 = 1) := by
  obtain ⟨R,wires⟩ := span_bound Table.rows
  refine ⟨max R (2^176) + 300,by omega,?_⟩
  intro a d w t x y lit
  simp only [AnyTick.old,AnyTick.localView,shift,Int.sub_neg,observeOrigin,layer,components] at lit
  obtain ⟨p,hp,hit⟩ := lit
  change p ∈ Row.bank a :: (System.loaded w ++ banks d ++ paths a.s) at hp
  simp only [List.mem_cons,List.mem_append] at hp
  rcases hp with rfl|((hp|hp)|hp)
  · obtain ⟨i,hi⟩ := (Row.standard.pixels a _ _ _).mp hit
    rw [Row.scene] at hi
    have box := ((Row.cell i).station a.s).bound _ _ _ hi
    have mid := Guard.center a i
    have small : i.val < 657 := i.isLt
    simp only [Guard.column,Guard.pitchX,Close] at mid box
    omega
  · obtain ⟨j,rfl⟩ := loaded_mem w p hp
    have := loader_bound _ _ _ _ _ hit
    omega
  · obtain ⟨i,rfl⟩ := banks_mem d p hp
    have := memory_bound _ _ _ _ _ hit
    omega
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨b,hb⟩,_,inside⟩ := List.mem_flatMap.mp hv
    have box := wires b hb (a.s b.id) _ v inside t _ _ hit
    simp only [Close] at box
    omega

#print axioms reference_support
end CA.SerialLine.Planar
