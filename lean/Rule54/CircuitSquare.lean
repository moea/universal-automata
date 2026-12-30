import SquareTest
import SparseOccurrence
import UnrestrictedCensus

/-! # A fixed filled square on circuit starts

Compare the whole read layer and all the waiting layers above it with
generation zero of a reference run. Its bottom edge supplies the data
and the next block row up supplies the guards. Thus the same square
works at each genuine crossing, and an arbitrary occurrence still
has to pass the unrestricted sparse test. -/
namespace CA.Weak.CircuitOccurrence
open Detector.Unrestricted

/-- At a genuine read, every tile in the chosen columns at or above
the read layer agrees with its counterpart on the reference input.
The column for source offset i has block index s*k-Z-i. -/
private def Displays (c : Chart) (r : Rule) (E : Rule54.Row → Config Bool) : Prop :=
  ∀ (a v : Rule54.Row) (k : Nat) (Z : Int),
    (∀ i : Int, lo-2 ≤ i → i ≤ hi+1 → Rule54.steps k a (Z+i) = v i) →
    ∀ i : Int, lo ≤ i → i ≤ hi → ∀ j : Int, j ≤ 0 →
    ∀ x y : Nat, x < c.W → y < c.H →
      tiles c (iter r.ca.step (c.G*k+c.d) (E a)) (j-k) (c.s*k-Z-i) x y =
      tiles c (iter r.ca.step c.d (E v)) j (-i) x y

namespace Wire
variable {r : Rule} {T : Tower} {g : List (Nat × Nat × Bool)}

/-- Binary incoming symbols are essential. For an arbitrary tower,
different nonzero symbols could encode the same source bit. -/
private theorem binary (ok : T.Valid r local54) (later : T.later = [0,1])
    (a : Rule54.Row) (k : Nat) (i : Int) :
    T.gen (fun j => (a (-j)).toNat) k i = (Rule54.steps k a (T.s*k-i)).toNat := by
  have mem : T.gen (fun j => (a (-j)).toNat) k i ∈ [0,1] := by
    cases k with
    | zero => simp only [Tower.gen]; cases a (-i) <;> decide
    | succ k =>
      rw [← later]
      exact (ok.block_sound _ (ok.checked_rows.2 _ (symbols ok a) k i)).2.2.1
  have e := (ok.bits a k i).trans (congrFun (Detector.same k a) _)
  rw [← e]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h <;> rw [h] <;> rfl

private theorem layer (ok : T.Valid r local54) (a : Rule54.Row) (t : Nat) (j i : Int)
    (hj : j ≤ 0) (x y : Nat) (hx : x < T.b.W) (hy : y < T.b.H) :
    tiles (chart T g) (iter r.ca.step t (T.plane a)) j i x y =
      block T r (t-T.G*(-j).toNat)
        ((T.gen (fun p => (a (-p)).toNat) (-j).toNat).shift i) x y := by
  dsimp only [tiles,chart]
  rw [ok.assembly,atTile _ hx hy,Tower.ev,if_pos hj]
  rfl

/-- Clock zero has a framed state. Only the exterior of the tile
depends on the frame, even for pixels on its inner boundary. -/
private theorem waiting (ok : T.Valid r local54) (w : Row) (x y : Nat)
    (hx : x < T.b.W) (hy : y < T.b.H) :
    block T r 0 w x y = T.b.cell T.rest x y := by
  have cast (n : Nat) : ((n:Int)+1).toNat = n+1 := by omega
  simp only [block,Shape.cell,Shape.state,Tower.start,cellAt,cast,Nat.testBit_or,
    Nat.testBit_and,T.b.ok_inner ok.shape x y hx hy,
    T.b.frame_inner ok.shape (T.seams w) 0 x y hx hy,Bool.and_true,Bool.or_false]

private theorem displays (ok : T.Valid r local54) (later : T.later = [0,1])
    (near : T.K = [0,1,2]) (early : T.d < T.G) : Displays (chart T g) r T.plane := by
  intro a v k Z showRow i il ih j hj x y hx hy
  rw [layer ok _ _ _ _ (by omega) _ _ hx hy, layer ok _ _ _ _ hj _ _ hx hy]
  dsimp only [chart]
  by_cases now : j = 0
  · subst j
    rw [show (-(0-(k:Int))).toNat = k by omega, show (-(0:Int)).toNat = 0 by omega,
        Nat.add_sub_cancel_left, Nat.mul_zero,Nat.sub_zero,Tower.gen]
    refine congrFun (congrFun ((localPictures ok ?_).2.1 T.d) x) y
    intro p hp
    rw [near] at hp
    have span : 0 ≤ p ∧ p ≤ 2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      omega
    simp only [Row.shift,binary ok later]
    rw [show -(-i+p) = i-p by omega,show T.s*k-(T.s*k-Z-i+p)=Z+(i-p) by omega,
        showRow _ (by omega) (by omega)]
  · have big (u : Nat) : T.G*u+T.d ≤ T.G*(u+1) := by rw [Nat.mul_succ]; omega
    have aClock := Nat.le_trans (big k) (Nat.mul_le_mul_left T.G
      (show k+1 ≤ (-(j-k)).toNat by omega))
    have bClock := Nat.le_trans (big 0) (Nat.mul_le_mul_left T.G
      (show 0+1 ≤ (-j).toNat by omega))
    rw [Nat.sub_eq_zero_of_le aClock,
        Nat.sub_eq_zero_of_le (show T.d ≤ T.G*(-j).toNat by omega),
        waiting ok _ x y hx hy,waiting ok _ x y hx hy]

end Wire

namespace Stripe81
open CA.Stripe

private theorem layer (a : Rule54.Row) (t : Nat) (j i : Int) (x y : Nat)
    (hx : x < 64) (hy : y < 128) :
    tiles (chart guards) (iter (Rule.ofNat 81).ca.step t (plane a)) j i x y =
      view .r54 (tile local54 a i j) (phase j t) x y := by
  have init : plane a = whole 64 128 (ev (valid .r54) a) 0 := begins _ _
  dsimp only [tiles,chart]
  rw [init,(tiling (valid .r54) a t).whole_eq _ (Nat.le_refl _)]
  exact atTile (ev (valid .r54) a) hx hy i j t

/-- All upper rows have the same negative clock on the two runs.
Their pictures can alternate, but are independent of the tile's inputs. -/
private theorem displays : Displays (chart guards) (Rule.ofNat 81) plane := by
  intro a v k Z showRow i il ih j hj x y hx hy
  rw [layer _ _ _ _ _ _ hx hy,layer _ _ _ _ _ _ hx hy]
  dsimp only [chart]
  rw [show phase (j-k) (516*k+4) = phase j 4 by
    rw [phase,phase,if_pos hj,if_pos (show j-(k:Int) ≤ 0 by omega)]; omega]
  by_cases now : j = 0
  · subst j
    have eq : iter (rowStep local54) k a = Rule54.steps k a := Detector.same k a
    rw [tile,tile,if_pos (show (0:Int)-k ≤ 0 by omega),if_pos (Int.le_refl _),
        show (-(0-(k:Int))).toNat = k by omega, eq]
    simp only [Int.zero_mul,Int.neg_zero,Int.toNat_zero,iter]
    rw [show -(0-Z-i)-1=Z+(i-1) by omega,show -(0-Z-i)=Z+i by omega,
        show Z+i+1=Z+(i+1) by omega,Int.neg_neg,
        showRow (i-1) (by omega) (by omega),showRow i (by omega) (by omega),
        showRow (i+1) (by omega) (by omega)]
  · have pre : phase j 4 < 0 := by rw [phase,if_pos hj]; omega
    simp only [view,CA.Stripe.word,tag,if_pos pre]

end Stripe81

section Square

variable {c : Chart} {r : Rule} {E : Rule54.Row → Config Bool} {m : Masks}

private def side (c : Chart) : Int := c.W * (hi-lo+1)

/-- Normalize the corner to the chart's readout origin. -/
private theorem square_iff (c : Chart) (u b : Config Bool) :
    SquareHit r u (side c) (fun x y => b (c.W*(-hi)+x) (c.H-side c+y)) ↔
      ∃ (t : Nat) (X Y : Int), ∀ x y : Int, c.W*(-hi) ≤ x → x < c.W*(1-lo) →
        c.H-side c ≤ y → y < c.H → iter r.ca.step t u (X+x) (Y+y) = b x y := by
  have span : c.W*(-hi) + side c = c.W*(1-lo) := by
    rw [side,← Int.mul_add,show -hi+(hi-lo+1)=1-lo by omega]
  constructor
  · rintro ⟨t,X,Y,f⟩
    refine ⟨t,X-c.W*(-hi),Y-(c.H-side c),fun x y xl xr yl yr => ?_⟩
    have e := f (x-c.W*(-hi)) (y-(c.H-side c)) (by omega) (by omega) (by omega) (by omega)
    dsimp only at e
    rw [show X-c.W*(-hi)+x=X+(x-c.W*(-hi)) by omega,
        show Y-(c.H-side c)+y=Y+(y-(c.H-side c)) by omega,e,
        show c.W*(-hi)+(x-c.W*(-hi))=x by omega,
        show c.H-side c+(y-(c.H-side c))=y by omega]
  · rintro ⟨t,X,Y,f⟩
    refine ⟨t,X+c.W*(-hi),Y+(c.H-side c),fun x y xl xr yl yr => ?_⟩
    rw [Int.add_assoc,Int.add_assoc Y]
    exact f _ _ (by omega) (by omega) (by omega) (by omega)

private theorem decompose {w : Nat} (hw : 0 < w) (x : Int) :
    ∃ p : Nat, p < w ∧ x = w*(x/w) + (p:Int) := by
  have := Int.emod_nonneg x (show (w:Int) ≠ 0 by omega)
  have := Int.emod_lt_of_pos x (show (0:Int) < w by omega)
  have := Int.emod_add_mul_ediv x (w:Int)
  exact ⟨(x%w).toNat,by omega,by omega⟩

private theorem forward (model : Model c m r E) (showTiles : Displays c r E)
    (a v : Rule54.Row) (k : Nat) (Z : Int)
    (showRow : ∀ i : Int, lo-2 ≤ i → i ≤ hi+1 → Rule54.steps k a (Z+i) = v i) :
    SquareHit r (E a) (side c) (fun x y =>
      iter r.ca.step c.d (E v) (c.W*(-hi)+x) (c.H-side c+y)) := by
  apply (square_iff c _ (iter r.ca.step c.d (E v))).mpr
  refine ⟨c.G*k+c.d,c.W*(c.s*k-Z),-(c.H*(k:Int)),fun x y xl xr _ yr => ?_⟩
  have w : 0 < (c.W:Int) := by have := model.width; omega
  have h : 0 < (c.H:Int) := by have := model.height; omega
  have left := Int.le_ediv_of_mul_le w (show -hi*c.W ≤ x by rw [Int.mul_comm]; exact xl)
  have right := Int.ediv_lt_of_lt_mul w (show x < (1-lo)*c.W by rw [Int.mul_comm]; exact xr)
  have bot := Int.ediv_lt_of_lt_mul h (show y < 1*c.H by omega)
  obtain ⟨p,hp,ex⟩ := decompose model.width x
  obtain ⟨q,hq,ey⟩ := decompose model.height y
  have e := showTiles a v k Z showRow (-(x/c.W)) (by omega) (by omega)
    (y/c.H) (by omega) p q hp hq
  unfold tiles at e
  rw [Int.neg_neg,show c.s*k-Z- -(x/c.W) = c.s*k-Z+x/c.W by omega,
    Int.mul_sub (c.H:Int),Int.mul_add,
    Int.add_assoc,show c.H*(y/c.H)-c.H*k+q = -(c.H*(k:Int))+(c.H*(y/c.H)+q) by omega,
    ← ex,← ey] at e
  exact e

private theorem inside {i : Int} (il : lo ≤ i) (ih : i ≤ hi)
    {x : Nat} (hx : x < c.W) :
    c.W*(-hi) ≤ c.W*(-i)+x ∧ c.W*(-i)+x < c.W*(1-lo) := by
  have hw : (0:Int) ≤ c.W := by omega
  have := Int.mul_le_mul_of_nonneg_left (show -hi ≤ -i by omega) hw
  have h := Int.mul_le_mul_of_nonneg_left (show -i+1 ≤ 1-lo by omega) hw
  rw [Int.mul_add,Int.mul_one] at h
  omega

/-- Recover the sparse hit at the actual time and translation of the
candidate square. There is no alignment assumption on this match. -/
private theorem contains (model : Model c m r E)
    (large : 2*(c.H:Int) ≤ side c) (px : c.px < c.W)
    (guards : ∀ g ∈ c.guards, g.1 < c.W ∧ g.2.1 < c.H)
    (v : Rule54.Row) (hv : PlanarSource.Valid v) (u : Config Bool)
    (sq : SquareHit r u (side c) (fun x y =>
      iter r.ca.step c.d (E v) (c.W*(-hi)+x) (c.H-side c+y))) : c.hit r u := by
  obtain ⟨t,X,Y,f⟩ := (square_iff c _ (iter r.ca.step c.d (E v))).mp sq
  have hh := model.height
  refine ⟨t,X,Y,Short.hit_iff.mpr ?_,?_⟩
  · intro p hp
    obtain ⟨il,ih⟩ := Short.size.2.2 p hp
    obtain ⟨xl,xr⟩ := inside (c:=c) il ih px
    have d := (model.layers v c.d 0).read 0 (by simp) (by simp) (-p.1)
    simp only [tiles,Int.mul_zero,Int.zero_add,Int.natCast_zero,Int.zero_sub,Int.neg_neg,
      Rule54.steps] at d
    have bit : v p.1 = p.2 := by
      have mask : ∀ q ∈ Short.probes, PlanarSource.bit q.1 = q.2 := by decide +kernel
      exact (hv p.1 (List.mem_append_left _ (List.mem_map_of_mem hp))).trans (mask p hp)
    rw [Int.zero_add,show X+c.px-c.W*p.1=X+(c.W*(-p.1)+c.px) by rw [Int.mul_neg]; omega,
      f _ _ xl xr (by omega) (by omega),d,bit,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  · intro g hg
    obtain ⟨gx,gy⟩ := guards g hg
    have pos := inside (c:=c) (i:=0) (by decide) (by decide) gx
    simp only [Int.neg_zero,Int.mul_zero,Int.zero_add] at pos
    have guard := (model.layers v c.d (-1)).idle 0 (by simp) (by simp) 0 g hg
    simp only [tiles,Int.mul_zero,Int.zero_add,Int.mul_neg,Int.mul_one] at guard
    rw [Int.add_sub_assoc, f _ _ pos.1 pos.2 (by omega) (by omega),
      show (g.2.1:Int)-c.H = -(c.H:Int)+g.2.1 by omega,guard]

private theorem reads (model : Model c m r E) (ok : Aligned c m)
    (showTiles : Displays c r E) (large : 2*(c.H:Int) ≤ side c) (px : c.px < c.W)
    (guards : ∀ g ∈ c.guards, g.1 < c.W ∧ g.2.1 < c.H)
    (v : Rule54.Row) (hv : PlanarSource.Valid v) : SquareReads v r E := by
  refine ⟨side c,fun x y => iter r.ca.step c.d (E v) (c.W*(-hi)+x) (c.H-side c+y),
    by have := model.height; omega,fun a P ready display => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨t,X,e⟩ := display h
    exact forward model showTiles a v (4*t) (4*X) e
  · intro sq
    exact ((Occurrence.Sparse.shortReady ready).trans (transfer model ok a)).mpr
      (contains model large px guards v hv _ sq)

end Square

open PlanarRows

/-- Eight data sites plus two guards on wires, four on the stripe. -/
def probeBudget (n : Nat) : Nat := if n = 81 then 12 else 10

def RowsSquareAt (v : Rule54.Row) (r : Rule) (k : Nat) : Prop :=
  ∃ (s : Stamp) (c : Chart), c.guards.length ≤ 4 ∧
    Short.probes.length + c.guards.length = k ∧ Common s ∧ PlanarRows.Exterior s.paint ∧
    GridRead r s.paint ∧ SquareReads v r s.paint ∧
    ∀ a, (∃ k z, Short.Hit (Rule54.steps k a) z) ↔ c.hit r (s.paint a)

/-- Retain the facts needed to count distinct physical coordinates.
The guards are in the row of blocks above the eight data probes. -/
def RowsSquareDistinct (v : Rule54.Row) (r : Rule) (k : Nat) : Prop :=
  ∃ (s : Stamp) (c : Chart), 0 < c.W ∧
    (c.guards.map fun g => (g.1,g.2.1)).Nodup ∧
    (∀ g ∈ c.guards, g.1 < c.W ∧ g.2.1 < c.H) ∧
    c.guards.length ≤ 4 ∧ Short.probes.length + c.guards.length = k ∧
    Common s ∧ PlanarRows.Exterior s.paint ∧ GridRead r s.paint ∧ SquareReads v r s.paint ∧
    ∀ a, (∃ k z, Short.Hit (Rule54.steps k a) z) ↔ c.hit r (s.paint a)

private theorem brickSquare {W H k : Nat} (hw : 0 < W) (hh : 0 < H)
    (rest : Config Bool) (seed : Bool → Config Bool)
    {r : Rule} {c : Chart} {m : Masks}
    (model : Model c m r (brick W H rest seed)) (ok : Aligned c m)
    (showTiles : Displays c r (brick W H rest seed))
    (bounds : c.guards.length ≤ 4 ∧ Short.probes.length + c.guards.length = k ∧
      c.d < c.G ∧ 2*(c.H:Int) ≤ side c ∧ c.px < c.W ∧
      (c.guards.map fun g => (g.1,g.2.1)).Nodup ∧
      ∀ g ∈ c.guards, g.1 < c.W ∧ g.2.1 < c.H)
    {v : Rule54.Row} (hv : PlanarSource.Valid v) : RowsSquareDistinct v r k := by
  obtain ⟨s,e⟩ := painted hw hh rest seed
  obtain ⟨len,count,early,large,px,distinct,guards⟩ := bounds
  refine ⟨s,c,model.width,distinct,guards,len,count,common_brick hw hh e,brick_exterior hh e,?_⟩
  rw [funext e]
  exact ⟨circuitGrid model (by omega),reads model ok showTiles large px guards v hv,
    transfer model ok⟩

private theorem wireSquare {T : Tower} {r : Rule} {c : Chart} {m : Masks} {k : Nat}
    {v : Rule54.Row} (hv : PlanarSource.Valid v)
    (valid : T.Valid r local54) (model : Model c m r T.plane) (ok : Aligned c m)
    (shape : c = Wire.chart T c.guards)
    (checks : T.later = [0,1] ∧ T.K = [0,1,2] ∧ c.guards.length ≤ 4 ∧
      Short.probes.length + c.guards.length = k ∧ c.d < c.G ∧
      2*(c.H:Int) ≤ side c ∧ c.px < c.W ∧ (c.guards.map fun g => (g.1,g.2.1)).Nodup ∧
      ∀ g ∈ c.guards, g.1 < c.W ∧ g.2.1 < c.H) :
    RowsSquareDistinct v r k := by
  obtain ⟨hw,hh⟩ := T.b.ok_pos valid.shape
  refine brickSquare hw hh (T.b.cell T.rest) (fun b => T.b.cell (T.cap b))
    model ok ?_ checks.2.2 hv
  have early := checks.2.2.2.2.1
  rw [shape] at early ⊢
  exact Wire.displays valid checks.1 checks.2.1 early

private theorem stripeSquare {v : Rule54.Row} (hv : PlanarSource.Valid v) :
    RowsSquareDistinct v (Rule.ofNat 81) (probeBudget 81) := by
  obtain ⟨m,model,ok⟩ := Stripe81.verifiedChart
  exact brickSquare (W:=64) (H:=128) (by decide) (by decide)
    (CA.Stripe.valid .r54).rest (CA.Stripe.valid .r54).seed
    model ok Stripe81.displays (by decide) hv

private def certifiedSquares {v : Rule54.Row} (hv : PlanarSource.Valid v) :
    List {n : Nat // RowsSquareDistinct v (Rule.ofNat n) (probeBudget n)} :=
  [⟨81,stripeSquare hv⟩,
   ⟨452,wireSquare hv Host452.valid Host452.model Host452.aligned rfl (by decide)⟩,
   ⟨1476,wireSquare hv Host1476.valid Host1476.model Host1476.aligned rfl (by decide)⟩,
   ⟨1736,wireSquare hv Host1736.valid Host1736.model Host1736.aligned rfl (by decide)⟩,
   ⟨1808,wireSquare hv Host1808.valid Host1808.model Host1808.aligned rfl (by decide)⟩,
   ⟨1816,wireSquare hv Host1816.valid Host1816.model Host1816.aligned rfl (by decide)⟩,
   ⟨1872,wireSquare hv Host1872.valid Host1872.model Host1872.aligned rfl (by decide)⟩,
   ⟨1880,wireSquare hv Host1880.valid Host1880.model Host1880.aligned rfl (by decide)⟩,
   ⟨1988,wireSquare hv Host1988.valid Host1988.model Host1988.aligned rfl (by decide)⟩,
   ⟨3200,wireSquare hv Host3200.valid Host3200.model Host3200.aligned rfl (by decide)⟩,
   ⟨3208,wireSquare hv Host3208.valid Host3208.model Host3208.aligned rfl (by decide)⟩,
   ⟨3216,wireSquare hv Host3216.valid Host3216.model Host3216.aligned rfl (by decide)⟩,
   ⟨3232,wireSquare hv Host3232.valid Host3232.model Host3232.aligned rfl (by decide)⟩,
   ⟨3240,wireSquare hv Host3240.valid Host3240.model Host3240.aligned rfl (by decide)⟩,
   ⟨3248,wireSquare hv Host3248.valid Host3248.model Host3248.aligned rfl (by decide)⟩,
   ⟨3264,wireSquare hv Host3264.valid Host3264.model Host3264.aligned rfl (by decide)⟩,
   ⟨3272,wireSquare hv Host3272.valid Host3272.model Host3272.aligned rfl (by decide)⟩,
   ⟨3280,wireSquare hv Host3280.valid Host3280.model Host3280.aligned rfl (by decide)⟩,
   ⟨3296,wireSquare hv Host3296.valid Host3296.model Host3296.aligned rfl (by decide)⟩,
   ⟨3304,wireSquare hv Host3304.valid Host3304.model Host3304.aligned rfl (by decide)⟩,
   ⟨3712,wireSquare hv Host3712.valid Host3712.model Host3712.aligned rfl (by decide)⟩,
   ⟨3720,wireSquare hv Host3720.valid Host3720.model Host3720.aligned rfl (by decide)⟩,
   ⟨3744,wireSquare hv Host3744.valid Host3744.model Host3744.aligned rfl (by decide)⟩,
   ⟨3776,wireSquare hv Host3776.valid Host3776.model Host3776.aligned rfl (by decide)⟩,
   ⟨3784,wireSquare hv Host3784.valid Host3784.model Host3784.aligned rfl (by decide)⟩,
   ⟨3808,wireSquare hv Host3808.valid Host3808.model Host3808.aligned rfl (by decide)⟩]

/-- All 26 circuit classes admit a square on exactly the same input
as the grid and sparse tests. The caps are the only variable layer. -/
theorem catalogueRowsSquareDistinct (v : Rule54.Row) (hv : PlanarSource.Valid v)
    {n : Nat} (hn : n ∈ rulesD) : RowsSquareDistinct v (Rule.ofNat n) (probeBudget n) := by
  have index : (certifiedSquares hv).map Subtype.val = rulesD := rfl
  rw [← index,List.mem_map] at hn
  obtain ⟨w,_,rfl⟩ := hn
  exact w.property

theorem catalogueRowsSquareAt (v : Rule54.Row) (hv : PlanarSource.Valid v)
    {n : Nat} (hn : n ∈ rulesD) : RowsSquareAt v (Rule.ofNat n) (probeBudget n) := by
  obtain ⟨s,c,_,_,_,rest⟩ := catalogueRowsSquareDistinct v hv hn
  exact ⟨s,c,rest⟩

end CA.Weak.CircuitOccurrence
