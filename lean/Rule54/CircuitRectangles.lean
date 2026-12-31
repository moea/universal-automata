import CircuitPictures
import SquareTest

/-! # Filled observers for contiguous words

Read a word from right to left along the bottom block row. The row
immediately above supplies the guards. One comparison with the picture
of the zero-padded word works for every height covering both rows.
The source row, time of occurrence and translation are unrestricted. -/
namespace CA.Weak.CircuitOccurrence

/-- An occurrence of a contiguous word at any generation and any position. -/
def WordOccurs (w : List Bool) (a : Rule54.Row) : Prop :=
  ∃ (k : Nat) (z : Int), ∀ (i : Nat) (hi : i < w.length), Rule54.steps k a (z+i) = w[i]

/-- All pixels of the translated rectangle must agree, including the interior. -/
def RectHit (r : Rule) (u : Config Bool) (W H : Int) (b : Config Bool) : Prop :=
  ∃ (t : Nat) (X Y : Int), ∀ x y : Int, 0 ≤ x → x < W → 0 ≤ y → y < H →
    iter r.ca.step t u (X+x) (Y+y) = b x y

def wordRow (w : List Bool) (i : Int) : Bool :=
  if i < 0 then false else w[i.toNat]?.getD false

def Chart.wordWidth (c : Chart) (w : List Bool) : Int := c.W * (w.length : Int)

/-- In the reference run tile column zero carries the first bit and
column 1-N the last. Shift the top left corner of the crop to (0,0).
Only the restriction to the indicated rectangle is used. -/
def Chart.wordPicture (c : Chart) (r : Rule) (E : Rule54.Row → Config Bool)
    (w : List Bool) (height : Int) : Config Bool :=
  fun x y => iter r.ca.step c.d (E (wordRow w)) (c.W-c.wordWidth w+x) (c.H-height+y)

variable {c : Chart} {m : Masks} {r : Rule} {E : Rule54.Row → Config Bool}

/-- Move the origin of a candidate match to the chart origin of
the reference run. The candidate need not be aligned to the chart. -/
private theorem origin (c : Chart) (w : List Bool) (height : Int) (u : Config Bool) :
    RectHit r u (c.wordWidth w) height (c.wordPicture r E w height) ↔
      ∃ (t : Nat) (X Y : Int), ∀ x y : Int, c.W-c.wordWidth w ≤ x → x < c.W →
        c.H-height ≤ y → y < c.H →
        iter r.ca.step t u (X+x) (Y+y) = iter r.ca.step c.d (E (wordRow w)) x y := by
  let L := (c.W:Int)-c.wordWidth w
  let T := (c.H:Int)-height
  constructor
  · rintro ⟨t,X,Y,f⟩
    refine ⟨t,X-L,Y-T,fun x y xl xr yt yb => ?_⟩
    have e := f (x-L) (y-T) (by omega) (by omega) (by omega) (by omega)
    change _ = iter r.ca.step c.d (E (wordRow w)) (L+(x-L)) (T+(y-T)) at e
    rw [show L+(x-L) = x by omega, show T+(y-T) = y by omega] at e
    rwa [show X-L+x = X+(x-L) by omega, show Y-T+y = Y+(y-T) by omega]
  · rintro ⟨t,X,Y,f⟩
    refine ⟨t,X+L,Y+T,fun x y xl xr yt yb => ?_⟩
    rw [Int.add_assoc,Int.add_assoc Y]
    exact f _ _ (by omega) (by omega) (by omega) (by omega)

private theorem pixel {w : Nat} (hw : 0 < w) (x : Int) :
    ∃ p : Nat, p < w ∧ x = w*(x/w) + (p:Int) := by
  have := Int.emod_nonneg x (show (w:Int) ≠ 0 by omega)
  have := Int.emod_lt_of_pos x (show (0:Int) < w by omega)
  have := Int.emod_add_mul_ediv x (w:Int)
  exact ⟨(x%w).toNat,by omega,by omega⟩

private theorem wordRow_at (w : List Bool) (i : Nat) (hi : i < w.length) :
    wordRow w i = w[i] := by
  simp [wordRow,List.getElem?_eq_getElem hi]

/-- The time and chart origin are independent of the height. Increasing
the height adds rows above the same bottom edge. -/
private theorem display (model : Model c m r E) (pictures : UniformPictures c r E)
    {w : List Bool} {a : Rule54.Row} (hit : WordOccurs w a) (height : Int) :
    RectHit r (E a) (c.wordWidth w) height (c.wordPicture r E w height) := by
  obtain ⟨k,z,row⟩ := hit
  apply (origin c w height _).mpr
  refine ⟨c.G*k+c.d,c.W*(c.s*k-z),-(c.H*(k:Int)),fun x y xl xr _ yb => ?_⟩
  have W := Int.natCast_pos.mpr model.width
  have H := Int.natCast_pos.mpr model.height
  have left := Int.le_ediv_of_mul_le W (show (1-(w.length:Int))*c.W ≤ x by
    rw [Int.mul_comm,Int.mul_sub,Int.mul_one]; exact xl)
  have right := Int.ediv_lt_of_lt_mul W (show x < 1*c.W by omega)
  have bot := Int.ediv_lt_of_lt_mul H (show y < 1*c.H by omega)
  obtain ⟨p,hp,ex⟩ := pixel model.width x
  obtain ⟨q,hq,ey⟩ := pixel model.height y
  have read (i : Int) (lo : 0 ≤ i) (hi : i < w.length) :
      Rule54.steps k a (z+i) = wordRow w i := by
    have h := (row i.toNat (by omega)).trans (wordRow_at w i.toNat (by omega)).symm
    rwa [Int.toNat_of_nonneg lo] at h
  have e := pictures a _ k z _ (read (-(x/c.W)) (by omega) (by omega))
    (y/c.H) (by omega) p q hp hq
  unfold tiles at e
  rw [Int.neg_neg,show c.s*k-z- -(x/c.W) = c.s*k-z+x/c.W by omega,
    Int.mul_sub (c.H:Int),Int.mul_add,Int.add_assoc,
    show c.H*(y/c.H)-c.H*k+q = -(c.H*(k:Int))+(c.H*(y/c.H)+q) by omega,
    ← ex,← ey] at e
  exact e

/-- Every height covering the data and guard rows works. In the reverse
direction extract both rows at the actual time and place of the match. -/
theorem word_rectangle (model : Model c m r E) (ok : Aligned c m)
    (pictures : UniformPictures c r E) (px : c.px < c.W) (guards : c.GuardsValid)
    (w : List Bool) (zero : false ∈ w) (one : true ∈ w) (a : Rule54.Row)
    (height : Int) (enough : 2*(c.H:Int) ≤ height) :
    WordOccurs w a ↔ RectHit r (E a) (c.wordWidth w) height (c.wordPicture r E w height) := by
  refine ⟨fun hit => display model pictures hit height,fun hit => ?_⟩
  obtain ⟨t,X,Y,f⟩ := (origin c w height _).mp hit
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp zero
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp one
  have hh := model.height
  have ref := show_row model (wordRow w) 0 0
  simp only [Nat.mul_zero,Nat.zero_add,Int.natCast_zero,Int.mul_zero,Int.neg_zero,
    Int.sub_zero,Int.zero_add,Rule54.steps] at ref
  let u := iter r.ca.step t (E a)
  have read (n : Nat) (hn : n < w.length) : c.readout u X Y n = w[n] := by
    have left := Int.mul_le_mul_of_nonneg_left (show (n:Int)+1 ≤ w.length by omega)
      (show (0:Int) ≤ c.W by omega)
    rw [Int.mul_add,Int.mul_one] at left
    have right := Int.mul_nonneg (show (0:Int) ≤ c.W by omega) (show (0:Int) ≤ n by omega)
    have d := (congrFun ref.1 (n:Int)).trans (wordRow_at w n hn)
    simp only [Chart.readout,Int.zero_add] at d
    unfold u
    rw [Chart.readout,Int.add_sub_assoc,
      f _ _ (by unfold Chart.wordWidth; omega) (by omega) (by omega) (by omega),d]
  have idle : c.guarded u X Y := by
    have wide : (c.W:Int) ≤ c.wordWidth w := by
      have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ w.length by omega)
        (show (0:Int) ≤ c.W by omega)
      rwa [Int.mul_one] at this
    intro g hg
    obtain ⟨gx,gy⟩ := guards.1 g hg
    have h := ref.2 g hg
    simp only [Int.zero_add] at h
    unfold u
    rw [Int.add_sub_assoc,f _ _ (by omega) (by omega) (by omega) (by omega),h]
  have diff : c.readout u X Y i ≠ c.readout u X Y j := by
    rw [read i hi,read j hj,ei,ej]; decide
  obtain ⟨_,k,z,_,_,eq⟩ := recover_row model ok a t X Y idle ⟨i,j,diff⟩
  exact ⟨k,z,fun n hn => (congrFun eq (n:Int)).symm.trans (read n hn)⟩

/-- Two block rows always suffice for a mixed word. The same bottom
edge also gives a filled square whenever the word is wide enough. -/
def WordReads (c : Chart) (r : Rule) (E : Rule54.Row → Config Bool) : Prop :=
  ∀ w : List Bool, false ∈ w → true ∈ w → ∀ a : Rule54.Row,
    (WordOccurs w a ↔ RectHit r (E a) (c.wordWidth w) (2*(c.H:Int))
      (c.wordPicture r E w (2*(c.H:Int)))) ∧
    (2*(c.H:Int) ≤ c.wordWidth w → (WordOccurs w a ↔ SquareHit r (E a) (c.wordWidth w)
      (c.wordPicture r E w (c.wordWidth w))))

theorem wordReads (model : Model c m r E) (ok : Aligned c m)
    (pictures : UniformPictures c r E) (px : c.px < c.W) (guards : c.GuardsValid) :
    WordReads c r E := by
  intro w zero one a
  exact ⟨word_rectangle model ok pictures px guards w zero one a _ (Int.le_refl _),
    fun h => word_rectangle model ok pictures px guards w zero one a _ h⟩

theorem WordReads.flip (h : WordReads c r E) :
    WordReads c.flip r.exch (fun a => neg (E a)) := by
  have cancel (a b : Bool) : (!a) = (!b) ↔ a = b := by cases a <;> cases b <;> decide
  simpa only [WordReads,RectHit,SquareHit,Chart.wordPicture,Chart.wordWidth,Chart.flip,
    Rule.iter_exch,neg,cancel] using h

end CA.Weak.CircuitOccurrence
