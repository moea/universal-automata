import SerialFinal
import MarkerReduction
import PairDecode
import SourceValue

/-! The decoder on the installed machine.

At the first hit the memory diagonal of the printed start carries the
painted line of the prescribed write history and nothing else. Three
facts give this: no station, loader lane or route leg has a live site on
the diagonal; at the first-hit phase the memory part is the bare line;
and away from the terminal the patched orbit equals the reference orbit
five memory steps after nominal entry. -/
namespace CA.Echo.Port.Cross.Layout.Guard
open CA.Fabric CA.Fabric.Path
open CA.Gate (Point)
open CA.Gate.Node (translate)
open CA.Gate.Node.Guard (Box region within straight)

/-- A route leg that passes the memory guard has no live site on a memory diagonal. -/
theorem leg_off (a : Anchor) (bits : Nat → Bool) (c : Code) (h : c.ok=true)
    (ok : inspect a c = true) (i : Index) (t : Nat) (x y : Int)
    (hit : Fabric.front (make a bits c h).part t x y = true) : x-y ≠ center i := by
  have g := Gate.Node.Guard.within a bits c h t (x,y) hit
  have b := looked a c i ok
  simp only [Box.has] at g
  unfold avoids at b
  split at b
  · rename_i far
    omega
  simp only [Bool.and_eq_true,decide_eq_true_eq] at b
  have sep := b.1
  omega

theorem trips_off (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs = true) (ok : loop a cs = true)
    (v : Trip) (hv : v ∈ compile a bits r cs h) (i : Index) (t : Nat) (x y : Int)
    (hit : Fabric.front v.part t x y = true) : x-y ≠ center i := by
  induction cs generalizing a r with
  | nil => simp [compile] at hv
  | cons c cs ih =>
    simp only [loop,Bool.and_eq_true] at ok
    rw [compile,List.mem_cons] at hv
    rcases hv with rfl|tail
    · exact leg_off _ _ _ _ ok.1 i t x y hit
    · exact ih _ _ _ ok.2 tail

#print axioms trips_off
end CA.Echo.Port.Cross.Layout.Guard

namespace CA.AnyTick
open Gate Gate.Assembly Gate.Node Gate.Node.System Fabric Fabric.Path
open Echo.Port.Cross.Layout (Traffic translated_bound moved height)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-- The memory diagonal in the coordinates of the reference layout. -/
def onLine (x y : Int) : Prop := x-y = Echo.Port.Cross.Layout.Guard.center 0

/-- On the memory diagonal the whole installation is the memory part alone. -/
theorem memory_only (a : Row.Run) (d : Traffic) (w : Fin 2 → Loader.Train)
    (t : Nat) (x y : Int) (on : onLine x y) :
    layer (fabric a d w) t x y = front (moved (translate 1) d 0 hostRule (by decide)) t x y := by
  have on' : x-y = Guard.delta+2*height 0 := on
  rw [Guard.translation] at on'
  unfold height at on'
  apply Bool.eq_iff_iff.mpr
  rw [layer,components]
  change (∃ p ∈ Row.bank a :: (loaded w ++ banks d ++ paths a.s), _) ↔ _
  constructor
  · rintro ⟨p,h,e⟩
    rcases List.mem_cons.mp h with rfl|hp
    · obtain ⟨i,hi⟩ := (Row.standard.pixels a _ _ _).mp e
      rw [Row.scene] at hi
      have sc := ((Row.cell i).station a.s).bound _ _ _ hi
      have site := Guard.center a i
      simp only [Close] at sc
      omega
    · simp only [List.mem_append] at hp
      rcases hp with (hp|hp)|hp
      · obtain ⟨j,rfl⟩ := loaded_mem w p hp
        have l := Guard.upper j (w j) t x y e
        unfold Guard.firstY SerialLoader.row at l
        rw [Guard.translation] at l
        omega
      · obtain ⟨i,rfl⟩ := banks_mem d p hp
        have z : i = 0 := Fin.ext (by omega)
        subst z
        exact e
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
        obtain ⟨⟨s,hs⟩,_,inside⟩ := List.mem_flatMap.mp hv
        exact absurd on (Echo.Port.Cross.Layout.Guard.trips_off s.start (a.s s.id) _ s.code _
          (Echo.Port.Cross.Layout.Guard.drawing _ hs) v inside 0 t x y e)
  · intro h
    refine ⟨_,List.mem_cons_of_mem _ ?_,h⟩
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨0,by decide,rfl⟩,rfl⟩

#print axioms memory_only
end CA.AnyTick

namespace CA.Echo.Port.Cross.Layout
open Gate.Assembly
open Fabric.Relocate (image)

/-- Outside the access interval and with no crossing in progress, the memory
part is the painted line and nothing else. -/
theorem quiet_front (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461]) (q u : Nat)
    (late : 256 ≤ u) (quiet : ∀ w ∈ routes i, liveAt (u-128) w = false) :
    front d i r q u = Lead.spent 176 (d.W i) q (u-128) := by
  rw [front_strip d i r hr q u late]
  change cover (Lead.spent 176 (d.W i) q (u-128) ::
    beams ((routes i).filter (liveAt (u-128))) (d.buses q) (u-128)) = _
  have e : (routes i).filter (liveAt (u-128)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw
    rw [quiet w hw]
    simp
  rw [e]
  funext x y
  simp [beams,cover,join,Gate.Assembly.empty]

/-- The same statement in the coordinates of the installation. -/
theorem moved_quiet (z : Gate.Point) (d : Traffic) (r : Nat) (hr : r ∈ [453,461]) (t : Nat)
    (late : 256 ≤ phase t) (quiet : ∀ w ∈ routes 0, liveAt (phase t-128) w = false)
    (x y : Int) :
    Fabric.front (moved z d 0 r hr) t x y =
      Diagonal.Pair.Echo.field 176 (history (d.W 0) (epoch t+1))
        (epoch t*2^176+(phase t-128)) (x-z.1-height 0) (y-z.2+height 0) := by
  rw [moved,Fabric.Relocate.front_at]
  unfold image Gate.shift
  rw [front_at,quiet_front d 0 r hr _ _ late quiet]
  unfold place Gate.shift Lead.spent slice
  rw [show x-z.1-(height 0-20)-20+0 = x-z.1-height 0 by omega,
    show y-z.2-(-height 0-20)-20+0 = y-z.2+height 0 by omega]

#print axioms moved_quiet
end CA.Echo.Port.Cross.Layout

namespace CA.AnyTick
open Gate Gate.Assembly Gate.Node Gate.Node.System Fabric Fabric.Path
open Echo.Port.Cross.Layout (Traffic moved height)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-- Five memory steps after nominal entry, which is the tick of the first
hit, the patched orbit equals the reference orbit away from the terminal. -/
theorem after_entry (a : Row.Run) (d : Traffic) (w : Fin 2 → Loader.Train)
    (steps : follows a d w) (u : Nat) (first : before (station a) u) (x y : Int)
    (far : ¬ Close 46 (0,0) (x,y)) :
    run hostRule (2*u+10) (start a d w) x y = old a d w (u+5) x y := by
  have ten : run hostRule 10 (old a d w u) = old a d w (u+5) := by
    rw [←steps (u+5),←steps u,show 2*(u+5) = 2*u+10 by omega]
    exact (iter_add _ _ _ _).symm
  rw [show run hostRule (2*u+10) (start a d w) =
      run hostRule 10 (run hostRule (2*u) (start a d w)) from iter_add _ _ _ _,
    through a d w steps u first,←ten]
  apply cone
  intro i j close
  rw [patch,if_neg]
  intro inside
  have near := inside.1
  simp only [Close] at close far near
  omega

#print axioms after_entry
end CA.AnyTick

namespace CA.SerialLine.Planar
open Gate Gate.Node Gate.Node.System AnyTick Fabric
open Rule54Lean Tag SourceMachine U15Universal
open Echo.Port.Cross.Layout (height routes moved)
open Diagonal.Pair.Echo (decodeBit field)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

/-- Where line index zero sits in the printed start. -/
def lineX : Int := (translate 1).1+height 0-observeOrigin.1-aim.1
def lineY : Int := (translate 1).2-height 0-observeOrigin.2-aim.2

/-- Age of the line at the first hit when the interpreter stops after `n` moves. -/
def age (n : Nat) : Nat := edge (delay M z) n*2^176+(31916*2^160+5)

/-- **The memory diagonal at the first hit.** If the compiled interpreter
stops after `n` moves, then at the tick of the first hit the diagonal of the
plane that evolves from the printed start is the painted line of the
prescribed write history. -/
theorem hit_line (h : PinsOK M z) (n : Nat)
    (stops : StopsIn (tmStep u15) n (compile M 0 z)) (i : Int) :
    run hostRule (time M z n) (draw (anySites M z)) (i+lineX) (i+lineY) =
      field 176 (Echo.Port.history (writes (delay M z) (Stream15.input M z))
        (edge (delay M z) n+1)) (age M z n) i i := by
  let a := row M z
  let q := edge (delay M z) n
  let u := atSlot (station a) q
  have first : before (station a) u := by
    intro j yes
    rw [alarm_wire M z h,alarm_slot] at yes
    obtain ⟨k,hk,rfl⟩ := yes
    rw [stop_unique hk stops]
    exact Nat.le_refl _
  have tu : time M z n = 2*u+10 := rfl
  have uq : u = 2^176*q+31916*2^160+16 := rfl
  have ph : Echo.Port.Cross.Layout.phase (u+5) = 31916*2^160+133 := by
    rw [uq]; unfold Echo.Port.Cross.Layout.phase Echo.Port.Cross.Layout.period; omega
  have ep : Echo.Port.Cross.Layout.epoch (u+5) = q := by
    rw [uq]; unfold Echo.Port.Cross.Layout.epoch Echo.Port.Cross.Layout.period; omega
  have tr := Guard.translation
  unfold Guard.delta at tr
  have far : ¬ Close 46 (0,0) (i+lineX+aim.1,i+lineY+aim.2) := by
    intro c
    simp only [Close,lineX,lineY,observeOrigin] at c
    unfold height at c
    omega
  have on : onLine (i+lineX+aim.1+observeOrigin.1) (i+lineY+aim.2+observeOrigin.2) := by
    unfold onLine Echo.Port.Cross.Layout.Guard.center lineX lineY
    omega
  rw [translated,run_shift,tu]
  simp only [shift,Int.sub_neg]
  rw [after_entry a (memory M z) (word M z).train (unpatched M z h) u first _ _ far]
  simp only [old,localView,shift,Int.sub_neg]
  rw [memory_only a (memory M z) (word M z).train (u+5) _ _ on,
    Echo.Port.Cross.Layout.moved_quiet (translate 1) (memory M z) hostRule (by decide) (u+5)
      (by rw [ph]; decide)
      (by
        rw [ph]
        intro w hw
        simp only [routes,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl <;> decide),
    ep,ph]
  unfold age lineX lineY
  rw [show i+((translate 1).1+height 0-observeOrigin.1-aim.1)+aim.1+observeOrigin.1
        -(translate 1).1-height 0 = i by omega,
    show i+((translate 1).2-height 0-observeOrigin.2-aim.2)+aim.2+observeOrigin.2
        -(translate 1).2+height 0 = i by omega]
  rfl

/-- **Corollary 9.2.** Applied to the memory diagonal at the first hit,
the decoder returns the prescribed write bit of every slot up to the halting
command. -/
theorem decode_at_hit (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (m : Nat) (hm : m ≤ edge (delay M z) n) :
    decodeBit 176 (age M z n)
      (fun i => run hostRule (time M z n) (draw (anySites M z)) (i+lineX) (i+lineY)) m =
      writes (delay M z) (Stream15.input M z) m := by
  have e : (fun i : Int => run hostRule (time M z n) (draw (anySites M z)) (i+lineX) (i+lineY)) =
      fun i => field 176 (Echo.Port.history (writes (delay M z) (Stream15.input M z))
        (edge (delay M z) n+1)) (age M z n) i i :=
    funext (hit_line M z (pins M z) n stops)
  have le := Nat.mul_le_mul_right (2^176) hm
  rw [e,Diagonal.Pair.Echo.decode_field 176 (by decide) _ _ m (by unfold age; omega),
    Echo.Port.count_history,decide_eq_true (by omega),Bool.true_and]

/-- The diagonal also shows the age: its last live site is `age+1` places
from the write site, because slot zero carries the clock mark. -/
theorem age_at_hit (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) (i : Int) :
    (i = (age M z n : Int)+1 →
      run hostRule (time M z n) (draw (anySites M z)) (i+lineX) (i+lineY) = true) ∧
    ((age M z n : Int)+2 ≤ i →
      run hostRule (time M z n) (draw (anySites M z)) (i+lineX) (i+lineY) = false) := by
  rw [hit_line M z (pins M z) n stops i]
  constructor
  · intro e
    subst e
    rw [Diagonal.Pair.Echo.field_top 176 (by decide),Echo.Port.count_history,
      decide_eq_true (by omega),Bool.true_and]
    rfl
  · intro far
    exact Diagonal.Pair.Echo.field_beyond 176 (by decide) _ _ i far


/-- The diagonal that the decoder reads. -/
def diagonal (c : Scene) : Int → Bool := fun i => c (i+lineX) (i+lineY)

theorem running_before (x : Stream15.Frame) {k n : Nat} (h : k ≤ n)
    (on : Board.running x n = true) : Board.running x k = true := by
  induction n with
  | zero =>
    have e : k = 0 := by omega
    subst e; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n+1) with lt | ge
    · rw [Board.running,Bool.and_eq_true] at on
      exact ih (by omega) on.1
    · have e : k = n+1 := by omega
      subst e; exact on

/-- The decoded bit at offset `j` of generation `k`, for every offset
inside the generation's write interval. -/
theorem decode_cell (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (k : Nat) (hk : k ≤ n) (j : Nat)
    (hj : 49+42*k+12*j < 2*Echo.start (delay M z) k) :
    decodeBit 176 (age M z n)
      (diagonal (run hostRule (time M z n) (draw (anySites M z))))
      (first (delay M z) k+12*j) =
      Stream15.Serial.bit (Stream15.frame (Stream15.input M z) k).row j := by
  have halted := (Board.stops_iff (Stream15.input M z) n).mp
    ((Stream15.exact_time n _ _ (Stream15.enough (compile M 0 z))).mpr stops)
  have on : Board.running (Stream15.input M z) k = true := running_before _ hk halted.1
  have mono := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show delay M z+k ≤ delay M z+n by omega)
  have fk : first (delay M z) k = 2*Echo.start (delay M z) k+49+42*k := by
    unfold first Together.atSlot OnePort.Three.field OnePort.write Echo.start
    simp only [Nat.add_zero]; omega
  have sk : Echo.start (delay M z) k ≤ Echo.start (delay M z) n := by
    unfold Echo.start; exact mono
  rw [show diagonal (run hostRule (time M z n) (draw (anySites M z))) =
      fun i => run hostRule (time M z n) (draw (anySites M z)) (i+lineX) (i+lineY) from rfl,
    decode_at_hit M z n stops _ (by unfold edge; omega),
    interval _ k _ _ (by omega) (by omega)]
  unfold burst
  rw [if_pos ⟨by omega,by omega⟩,
    show (first (delay M z) k+12*j-first (delay M z) k)/12 = j by omega]
  unfold Board.written
  rw [if_pos on]

/-- **Every frame.** The decoded bits at the write slots of generation `k`
are the serial code of the interpreter's row after `k` moves, for every
`k` up to and including the halting move. -/
theorem decode_row (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (k : Nat) (hk : k ≤ n) (j : Nat)
    (hj : j < 3*((Stream15.input M z).row.length+2*k)) :
    decodeBit 176 (age M z n)
      (diagonal (run hostRule (time M z n) (draw (anySites M z))))
      (first (delay M z) k+12*j) =
      Stream15.Serial.bit (Stream15.frame (Stream15.input M z) k).row j := by
  have mg := margin (m := delay M z) (x := Stream15.input M z)
    (large (Stream15.input M z).row.length) k
  exact decode_cell M z n stops k hk j (by omega)

/-- **The first data slot.** Between the clock and slot `2T₀+49` nothing is
written, and that slot holds a one. So the diagonal determines `T₀`. -/
theorem decode_first (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    (∀ q, 0 < q → q < first (delay M z) 0 →
      decodeBit 176 (age M z n)
        (diagonal (run hostRule (time M z n) (draw (anySites M z)))) q = false) ∧
    decodeBit 176 (age M z n)
      (diagonal (run hostRule (time M z n) (draw (anySites M z))))
      (first (delay M z) 0) = true := by
  have big := large (Stream15.input M z).row.length
  have mg := margin (m := delay M z) (x := Stream15.input M z) big 0
  have pos := Loader.width_pos M z
  have f0 : first (delay M z) 0 = 2*Echo.start (delay M z) 0+49 := by
    unfold first Together.atSlot OnePort.Three.field OnePort.write Echo.start
    simp only [Nat.add_zero]; omega
  have s0 : Echo.start (delay M z) 0 ≤ Echo.start (delay M z) n := by
    unfold Echo.start
    exact Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)
  constructor
  · intro q q0 lt
    rw [show diagonal (run hostRule (time M z n) (draw (anySites M z))) =
        fun i => run hostRule (time M z n) (draw (anySites M z)) (i+lineX) (i+lineY) from rfl,
      decode_at_hit M z n stops _ (by unfold edge; omega)]
    by_cases early : q < enable (delay M z)
    · rw [prior _ _ _ early]
      exact decide_eq_false (by omega)
    · unfold enable at early
      have e : Echo.start (delay M z) 0 = 2^delay M z := by unfold Echo.start; simp
      rw [interval _ 0 _ _ (by omega) (by omega),burst,if_neg (by omega)]
  · have row := decode_row M z n stops 0 (Nat.zero_le _) 0 (by omega)
    rw [Nat.mul_zero,Nat.add_zero] at row
    rw [row]
    have cell := Stream15.Serial.field (Stream15.frame (Stream15.input M z) 0).row 0 0 pos
      (by decide)
    simpa using cell

/-- **The start of Theorem 7.1.** The thirteen added sites are off the memory
diagonal, so the same decoder reads the same history there. -/
theorem marked_line {B L : Int} (cfg : Marked.Clearance B L) (n : Nat)
    (stops : StopsIn (tmStep u15) n (compile M 0 z)) :
    diagonal (run hostRule (time M z n) (Marked.seedWith M z L)) =
      diagonal (run hostRule (time M z n) (draw (anySites M z))) := by
  let a := row M z
  let q := edge (delay M z) n
  let u := atSlot (station a) q
  have first : before (station a) u := by
    intro j yes
    rw [alarm_wire M z (pins M z),alarm_slot] at yes
    obtain ⟨k,hk,rfl⟩ := yes
    rw [stop_unique hk stops]
    exact Nat.le_refl _
  have tu : time M z n = 2*(u+5) := by
    have e : time M z n = 2*u+10 := rfl
    omega
  have safe : Marked.safeThrough M z (u+5) := by
    intro i yes
    exact Nat.le_trans (by omega : u+5-5 ≤ u) (first i yes)
  -- a live site of the reference orbit, far out on the memory diagonal
  let t0 : Nat := 31916*2^160+21
  let i0 : Int := ((31916*2^160+5 : Nat) : Int)+1
  have t0e : t0 = 31916*2^160+21 := rfl
  have ph : Echo.Port.Cross.Layout.phase t0 = 31916*2^160+133 := by
    rw [t0e]; unfold Echo.Port.Cross.Layout.phase Echo.Port.Cross.Layout.period; omega
  have ep : Echo.Port.Cross.Layout.epoch t0 = 0 := by
    rw [t0e]; unfold Echo.Port.Cross.Layout.epoch Echo.Port.Cross.Layout.period; omega
  have tr := Guard.translation
  unfold Guard.delta at tr
  have box := Start.translation
  have lit : old a (memory M z) (word M z).train t0
      (i0+(translate 1).1+height 0-observeOrigin.1)
      (i0+(translate 1).2-height 0-observeOrigin.2) = true := by
    simp only [old,localView,shift,Int.sub_neg]
    rw [memory_only a (memory M z) (word M z).train t0 _ _
        (by unfold onLine Echo.Port.Cross.Layout.Guard.center; omega),
      Echo.Port.Cross.Layout.moved_quiet (translate 1) (memory M z) hostRule (by decide) t0
        (by rw [ph]; decide)
        (by
          rw [ph]
          intro w hw
          simp only [routes,List.mem_cons,List.not_mem_nil,or_false] at hw
          rcases hw with rfl|rfl <;> decide),
      ep,ph,
      show i0+(translate 1).1+height 0-observeOrigin.1+observeOrigin.1-(translate 1).1-height 0
        = i0 by omega,
      show i0+(translate 1).2-height 0-observeOrigin.2+observeOrigin.2-(translate 1).2+height 0
        = i0 by omega,
      show 0*2^176+(31916*2^160+133-128) = 31916*2^160+5 by omega,
      Diagonal.Pair.Echo.field_top 176 (by decide),Echo.Port.count_history]
    rfl
  have wide := (cfg.bound _ _ _ _ _ _ lit).1
  have gap := cfg.gap
  funext i
  unfold diagonal
  rw [tu,Marked.layered M z cfg (u+5) safe]
  unfold MarkerGeometry.Overlay Assembly.join Marked.computer
  cases m : shift (3*L) 0 (Marked.localMark (u+5)) (i+lineX) (i+lineY)
  · rw [Bool.or_false]
  · exfalso
    have sm := Marked.mark_small (u+5) _ _ m
    simp only [MarkerGeometry.Small] at sm
    simp only [MarkerGeometry.Strip,observeOrigin] at wide
    simp only [lineX,lineY,observeOrigin] at sm
    have ab : -8 ≤ aim.1 ∧ aim.1 ≤ 8 ∧ -8 ≤ aim.2 ∧ aim.2 ≤ 8 := by decide
    unfold height at wide sm
    obtain ⟨b1,b2,b3,b4⟩ := box
    simp only [i0] at wide
    omega

theorem decode_marked {B L : Int} (cfg : Marked.Clearance B L) (n : Nat)
    (stops : StopsIn (tmStep u15) n (compile M 0 z)) (m : Nat)
    (hm : m ≤ edge (delay M z) n) :
    decodeBit 176 (age M z n)
      (diagonal (run hostRule (time M z n) (Marked.seedWith M z L))) m =
      writes (delay M z) (Stream15.input M z) m := by
  rw [marked_line M z cfg n stops]
  exact decode_at_hit M z n stops m hm

/-- Letters of a row, from its serial code. -/
def letters (f : Nat → Bool) (len : Nat) : List Stream15.Letter :=
  (List.range len).map fun i => (f (3*i+1),f (3*i+2))

theorem letters_bit (xs : List Stream15.Letter) :
    letters (Stream15.Serial.bit xs) xs.length = xs := by
  apply List.ext_getElem
  · simp [letters]
  · intro i h1 h2
    have a := Stream15.Serial.field xs i 1 h2 (by decide)
    have b := Stream15.Serial.field xs i 2 h2 (by decide)
    simp only [Nat.succ_ne_zero,if_false,if_true] at a b
    simp only [letters,List.getElem_map,List.getElem_range]
    rw [a,b,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h2]
    rfl

/-- The row that the decoder reads for generation `k`, given its length. -/
def rowAt (d : Int → Bool) (t m k len : Nat) : List Stream15.Letter :=
  letters (fun j => decodeBit 176 t d (first m k+12*j)) len

theorem row_at_hit (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (k : Nat) (hk : k ≤ n) :
    rowAt (diagonal (run hostRule (time M z n) (draw (anySites M z)))) (age M z n)
      (delay M z) k ((Stream15.input M z).row.length+2*k) =
      (Stream15.frame (Stream15.input M z) k).row := by
  have size := Stream15.size_frame (Stream15.input M z) k
  conv => rhs; rw [←letters_bit (Stream15.frame (Stream15.input M z) k).row,size]
  unfold rowAt letters
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  exact Prod.ext (decode_row M z n stops k hk (3*i+1) (by omega))
    (decode_row M z n stops k hk (3*i+2) (by omega))

/-- **The source tape.** If the source machine, started in `z`, reaches
`u` and stops there, then the plane at the first hit gives the tape of `u`
on both sides of the head: decode the last row from the memory diagonal
and apply `readTape`. -/
theorem source_tape (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (u : Fin N × Tape) (reach : Kleene.Reaches (sourceStep M) z u)
    (stop : sourceStep M u = none) :
    Stream15.Value.readTape
      ((rowAt (diagonal (run hostRule (time M z n) (draw (anySites M z)))) (age M z n)
        (delay M z) n ((Stream15.input M z).row.length+2*n)).map Prod.snd) =
      (u.2.right,u.2.left) := by
  rw [row_at_hit M z n stops n (Nat.le_refl _)]
  exact Stream15.Value.tape_at_halt M z u n reach stop stops

theorem source_tape_marked {B L : Int} (cfg : Marked.Clearance B L) (n : Nat)
    (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (u : Fin N × Tape) (reach : Kleene.Reaches (sourceStep M) z u)
    (stop : sourceStep M u = none) :
    Stream15.Value.readTape
      ((rowAt (diagonal (run hostRule (time M z n) (Marked.seedWith M z L))) (age M z n)
        (delay M z) n ((Stream15.input M z).row.length+2*n)).map Prod.snd) =
      (u.2.right,u.2.left) := by
  rw [marked_line M z cfg n stops]
  exact source_tape M z n stops u reach stop

/-! ### One map from the diagonal to the source tape -/

/-- The last live index up to `b`. -/
def top (d : Int → Bool) : Nat → Nat
  | 0 => 0
  | b+1 => if d ((b+1 : Nat) : Int) then b+1 else top d b

/-- The first index from `s` on at which `p` holds, within `fuel` steps. -/
def find (p : Nat → Bool) : Nat → Nat → Nat
  | 0,s => s
  | f+1,s => if p s then s else find p f (s+1)

theorem top_spec (d : Int → Bool) (a b : Nat) (on : d ((a+1 : Nat) : Int) = true)
    (off : ∀ i : Nat, a+2 ≤ i → d (i : Int) = false) (le : a+1 ≤ b) : top d b = a+1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    unfold top
    rcases Nat.lt_or_ge a b with lt | ge
    · rw [if_neg (by rw [off (b+1) (by omega)]; decide)]
      exact ih (by omega)
    · have e : b = a := by omega
      subst e
      rw [if_pos on]

theorem find_spec (p : Nat → Bool) (fuel s F : Nat) (le : s ≤ F) (enough : F-s ≤ fuel)
    (no : ∀ q, s ≤ q → q < F → p q = false) (yes : p F = true) : find p fuel s = F := by
  induction fuel generalizing s with
  | zero =>
    have e : s = F := by omega
    subst e; rfl
  | succ f ih =>
    unfold find
    rcases Nat.lt_or_ge s F with lt | ge
    · rw [if_neg (by rw [no s (Nat.le_refl _) lt]; decide)]
      exact ih (s+1) (by omega) (by omega) (fun q a b => no q (by omega) b)
    · have e : s = F := by omega
      subst e
      rw [if_pos yes]

theorem log_pow (k : Nat) : (2^k).log2 = k := by
  have nz : 2^k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have lo := (Nat.le_log2 nz).mpr (Nat.le_refl _)
  have hi := (Nat.log2_lt nz).mpr
    (Nat.pow_lt_pow_right (show 1 < 2 by decide) (Nat.lt_succ_self k))
  omega

/-- **The decoder.** It is given the memory diagonal and any bound on the
live part of the diagonal. It finds the age, the delay, the number of
interpreter moves and the row length on the diagonal itself. -/
def decodeTape (d : Int → Bool) (bound : Nat) : List Bool × List Bool :=
  let t := top d bound-1
  let e := (t-(31916*2^160+5))/2^176
  let f := find (fun q => decodeBit 176 t d q) e 1
  let m := ((f-49)/2).log2
  let n := e.log2-m-2
  let len := find (fun i => !decodeBit 176 t d (f+12*(3*i))) e 0
  Stream15.Value.readTape ((rowAt d t m n (len+2*n)).map Prod.snd)

/-- **Definition 30, the decoder clause.** If the source machine, started
in `z`, reaches `u` and stops there, the decoder applied to the plane at
the first hit returns the tape of `u` on both sides of the head. -/
theorem decode_tape (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (u : Fin N × Tape) (reach : Kleene.Reaches (sourceStep M) z u)
    (stop : sourceStep M u = none) (bound : Nat) (big : age M z n+1 ≤ bound) :
    decodeTape (diagonal (run hostRule (time M z n) (draw (anySites M z)))) bound =
      (u.2.right,u.2.left) := by
  have ages := fun i : Int => age_at_hit M z n stops i
  generalize ha : age M z n = a at ages big ⊢
  have on : diagonal (run hostRule (time M z n) (draw (anySites M z))) ((a+1 : Nat) : Int) =
      true := by
    have c : ((a+1 : Nat) : Int) = (a : Int)+1 := by omega
    rw [c]
    unfold diagonal
    exact (ages ((a : Int)+1)).1 rfl
  have off : ∀ i : Nat, a+2 ≤ i →
      diagonal (run hostRule (time M z n) (draw (anySites M z))) (i : Int) = false := by
    intro i le
    unfold diagonal
    exact (ages (i : Int)).2 (by omega)
  have t : top (diagonal (run hostRule (time M z n) (draw (anySites M z)))) bound-1 = a := by
    rw [top_spec _ a bound on off big]
    omega
  subst ha
  have pw := power (delay M z) n
  have e : (age M z n-(31916*2^160+5))/2^176 = edge (delay M z) n := by
    unfold age
    rw [Nat.add_sub_cancel,Nat.mul_div_cancel _ (Nat.two_pow_pos 176)]
  have mg := margin (m := delay M z) (x := Stream15.input M z)
    (large (Stream15.input M z).row.length) 0
  have f0 : first (delay M z) 0 = 2*2^delay M z+49 := by
    unfold first Together.atSlot OnePort.Three.field OnePort.write Echo.start
    simp only [Nat.add_zero]; omega
  have s0 : Echo.start (delay M z) 0 = 2^delay M z := by unfold Echo.start; simp
  have sn : 2^delay M z ≤ 2^(delay M z+n+2) :=
    Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)
  have quad : 2^(delay M z+n+2) = 4*2^(delay M z+n) := by
    rw [Nat.pow_succ,Nat.pow_succ]; omega
  have s1 : 2^delay M z ≤ 2^(delay M z+n) :=
    Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)
  have f : find (fun q => decodeBit 176 (age M z n)
      (diagonal (run hostRule (time M z n) (draw (anySites M z)))) q)
      (edge (delay M z) n) 1 = first (delay M z) 0 := by
    have df := decode_first M z n stops
    exact find_spec _ _ 1 _ (by omega) (by rw [pw]; omega)
      (fun q a b => df.1 q (by omega) b) df.2
  have m : ((first (delay M z) 0-49)/2).log2 = delay M z := by
    rw [f0,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 2),log_pow]
  have nn : (edge (delay M z) n).log2-delay M z-2 = n := by
    rw [pw,log_pow]; omega
  have len : find (fun i => !decodeBit 176 (age M z n)
      (diagonal (run hostRule (time M z n) (draw (anySites M z))))
      (first (delay M z) 0+12*(3*i))) (edge (delay M z) n) 0 =
      (Stream15.input M z).row.length := by
    apply find_spec _ _ 0 _ (Nat.zero_le _) (by rw [pw]; omega)
    · intro i _ lt
      have cell := decode_cell M z n stops 0 (Nat.zero_le _) (3*i) (by omega)
      have valid := Stream15.Serial.field (Stream15.frame (Stream15.input M z) 0).row i 0 lt
        (by decide)
      rw [Nat.add_zero] at valid
      change (!decodeBit 176 (age M z n) _ (first (delay M z) 0+12*(3*i))) = false
      rw [cell,valid]
      rfl
    · have cell := decode_cell M z n stops 0 (Nat.zero_le _)
        (3*(Stream15.input M z).row.length) (by omega)
      have out := Stream15.Serial.outside (Stream15.frame (Stream15.input M z) 0).row
        (3*(Stream15.input M z).row.length) (Nat.le_refl _)
      change (!decodeBit 176 (age M z n) _ (first (delay M z) 0+12*(3*_))) = true
      rw [cell,out]
      rfl
  unfold decodeTape
  simp only [t,e,f,m,nn,len]
  exact source_tape M z n stops u reach stop

/-- The same for the start of Theorem 7.1. -/
theorem decode_tape_marked {B L : Int} (cfg : Marked.Clearance B L) (n : Nat)
    (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (u : Fin N × Tape) (reach : Kleene.Reaches (sourceStep M) z u)
    (stop : sourceStep M u = none) (bound : Nat) (big : age M z n+1 ≤ bound) :
    decodeTape (diagonal (run hostRule (time M z n) (Marked.seedWith M z L))) bound =
      (u.2.right,u.2.left) := by
  rw [marked_line M z cfg n stops]
  exact decode_tape M z n stops u reach stop bound big

/-- **The colour exchange.** In the exchanged rule, started from the
complemented plane, the complemented diagonal decodes to the same history. -/
theorem decode_dual (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (m : Nat) (hm : m ≤ edge (delay M z) n) :
    decodeBit 176 (age M z n)
      (fun i => !diagonal (run dualRule (time M z n) (neg (draw (anySites M z)))) i) m =
      writes (delay M z) (Stream15.input M z) m := by
  have e : (fun i => !diagonal (run dualRule (time M z n) (neg (draw (anySites M z)))) i) =
      fun i => run hostRule (time M z n) (draw (anySites M z)) (i+lineX) (i+lineY) := by
    have e : time M z n = 2*atSlot (station (row M z)) (edge (delay M z) n)+10 := rfl
    have tu : time M z n = 2*(atSlot (station (row M z)) (edge (delay M z) n)+5) := by omega
    funext i
    unfold diagonal run
    rw [exchange,tu,Rule.iter_exch]
    simp [neg]
  rw [e]
  exact decode_at_hit M z n stops m hm

#print axioms hit_line
#print axioms decode_at_hit
#print axioms age_at_hit
#print axioms decode_row
#print axioms decode_first
#print axioms marked_line
#print axioms decode_marked
/-- The decoder in the exchanged rule reads the complemented diagonal. -/
theorem decode_tape_dual (n : Nat) (stops : StopsIn (tmStep u15) n (compile M 0 z))
    (u : Fin N × Tape) (reach : Kleene.Reaches (sourceStep M) z u)
    (stop : sourceStep M u = none) (bound : Nat) (big : age M z n+1 ≤ bound) :
    decodeTape (fun i => !diagonal (run dualRule (time M z n) (neg (draw (anySites M z)))) i)
      bound = (u.2.right,u.2.left) := by
  have e : (fun i => !diagonal (run dualRule (time M z n) (neg (draw (anySites M z)))) i) =
      diagonal (run hostRule (time M z n) (draw (anySites M z))) := by
    have e : time M z n = 2*atSlot (station (row M z)) (edge (delay M z) n)+10 := rfl
    have tu : time M z n = 2*(atSlot (station (row M z)) (edge (delay M z) n)+5) := by omega
    funext i
    unfold diagonal run
    rw [exchange,tu,Rule.iter_exch]
    simp [neg]
  rw [e]
  exact decode_tape M z n stops u reach stop bound big

#print axioms decode_dual
#print axioms decode_tape_marked
#print axioms decode_tape_dual
#print axioms source_tape
#print axioms source_tape_marked
#print axioms decode_tape
#print axioms decodeTape
end CA.SerialLine.Planar
