import PrintedRectangles
import PlanarRows

/-! Literal rectangles for starts obtained by painting a source row.
The central tile stores the nonnegative half before the negative half,
since the reader indexes rows and columns by absolute residues. The
horizontal cuts are symmetric, so reflection needs no second layout. -/
namespace CA.Weak.Rectangles.Window

/-- Common horizontal period on the two tails, central vertical period
or half-height, exterior vertical period, and choice of a finite band. -/
structure Layout where
  p : Nat
  h : Nat
  t : Nat
  bounded : Bool

def centered (n i : Nat) : Int := if i < n then i else (i:Int) - 2*n

def Layout.height (d : Layout) : Nat := if d.bounded then 2*d.h else d.h
def Layout.row (d : Layout) (j : Nat) : Int := if d.bounded then centered d.h j else j
def Layout.top (d : Layout) : Option Int := if d.bounded then some (-(d.h:Int)) else none
def Layout.bottom (d : Layout) : Option Int := if d.bounded then some d.h else none

def tile (c : Config Bool) (w h : Nat) (x y : Nat → Int) : Tile :=
  ⟨w,h,List.ofFn (fun j : Fin h => List.ofFn (fun i : Fin w => c (x i.val) (y j.val)))⟩

def caps (d : Layout) (c : Config Bool) : List Rectangle :=
  if d.bounded then
    [⟨none,none,none,d.top,tile c d.p d.t (fun i => i) (fun j => (j:Int)-d.h-d.t)⟩,
     ⟨none,none,d.bottom,none,tile c d.p d.t (fun i => i) (fun j => (j:Int)+d.h)⟩]
  else []

def rectangles (d : Layout) (n : Nat) (c : Config Bool) : List Rectangle :=
  caps d c ++
    [⟨none,some (-(n:Int)),d.top,d.bottom,
        tile c d.p d.height (fun i => (i:Int)-n-d.p) d.row⟩,
     ⟨some n,none,d.top,d.bottom,tile c d.p d.height (fun i => (i:Int)+n) d.row⟩,
     ⟨some (-(n:Int)),some n,d.top,d.bottom,tile c (2*n) d.height (centered n) d.row⟩]

theorem count (d : Layout) (n : Nat) (c : Config Bool) :
    (rectangles d n c).length ≤ 5 := by
  cases h : d.bounded <;> simp [rectangles,caps,h]

private theorem nonempty (d : Layout) (n : Nat) (c : Config Bool)
    (hh : 0 < d.h) (hn : 0 < n) :
    ∀ r ∈ rectangles d n c, ∃ x y : Int, r.covers x y = true := by
  intro r hr
  rcases List.mem_append.mp hr with cap | side
  · cases hb : d.bounded with
    | false => simp [caps, hb] at cap
    | true =>
      simp only [caps, hb, if_true, List.mem_cons, List.not_mem_nil, or_false] at cap
      rcases cap with rfl | rfl
      · exact ⟨0, -(d.h : Int) - 1, by simp [Rectangle.covers, Layout.top, hb, Option.all]; omega⟩
      · exact ⟨0, d.h, by simp [Rectangle.covers, Layout.bottom, hb, Option.all]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at side
    rcases side with rfl | rfl | rfl
    · refine ⟨-(n : Int) - 1, 0, ?_⟩
      cases hb : d.bounded <;> simp [Rectangle.covers, Layout.top, Layout.bottom, hb, Option.all, hh] <;> omega
    · refine ⟨n, 0, ?_⟩
      cases hb : d.bounded <;> simp [Rectangle.covers, Layout.top, Layout.bottom, hb, Option.all, hh]
    · refine ⟨0, 0, ?_⟩
      cases hb : d.bounded <;> simp [Rectangle.covers, Layout.top, Layout.bottom, hb, Option.all, hh, hn]

/-- Only the two tails need a horizontal period in the central band.
Each infinite cap has its own picture, at common periods p and t. -/
structure Periodic (d : Layout) (n : Nat) (c : Config Bool) : Prop where
  sides : ∀ x z y : Int, (x < -(n:Int) ∧ z < -(n:Int)) ∨ (n ≤ x ∧ n ≤ z) →
    x % d.p = z % d.p → c x y = c z y
  allRows : d.bounded = false → ∀ x y v : Int, y % d.h = v % d.h → c x y = c x v
  outer : d.bounded = true → ∀ x z y v : Int,
    (y < -(d.h:Int) ∧ v < -(d.h:Int)) ∨ (d.h ≤ y ∧ d.h ≤ v) →
    x % d.p = z % d.p → y % d.t = v % d.t → c x y = c z v

theorem tile_valid {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (c : Config Bool) (x y : Nat → Int) : (tile c w h x y).Valid := by
  refine ⟨hw, hh, List.length_ofFn, ?_⟩
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact List.length_ofFn

theorem tile_read {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (c : Config Bool) (f g : Nat → Int) (x y : Int) :
    (tile c w h f g).read x y = c (f (x%w).toNat) (g (y%h).toNat) := by
  have hx := Int.emod_lt_of_pos x (Int.natCast_pos.mpr hw)
  have hy := Int.emod_lt_of_pos y (Int.natCast_pos.mpr hh)
  simp only [tile, Tile.read, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos (show (y%h).toNat < h by omega), dif_pos (show (x%w).toNat < w by omega),
    Option.getD_some]

theorem centered_read (n : Nat) (x : Int) (lo : -(n:Int) ≤ x) (hi : x < n) :
    centered n (x%((2*n:Nat):Int)).toNat = x := by
  rw [Int.natCast_mul]
  by_cases pos : 0 ≤ x
  · rw [Int.emod_eq_of_lt pos (by omega)]
    unfold centered
    rw [if_pos (by omega), Int.toNat_of_nonneg pos]
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    unfold centered
    rw [if_neg (by omega)]
    omega

private theorem shifted {p n : Nat} (hp : 0 < p) (dvd : p ∣ n) (x : Int) :
    let i := ((x%p).toNat : Int)
    (i-n-p < -(n:Int) ∧ (i-n-p)%p = x%p) ∧
    ((n:Int) ≤ i+n ∧ (i+n)%p = x%p) := by
  have dp := Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr dvd)
  have ip := Int.natCast_pos.mpr hp
  have a := Int.emod_nonneg x (Int.ne_of_gt ip)
  have b := Int.emod_lt_of_pos x ip
  dsimp only
  rw [Int.toNat_of_nonneg a]
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · rw [Int.sub_emod_right,Int.sub_emod,dp,Int.sub_zero,Int.emod_emod,Int.emod_emod]
  · rw [Int.add_emod,dp,Int.add_zero,Int.emod_emod,Int.emod_emod]

private theorem row_read {d : Layout} {n : Nat} {c : Config Bool}
    (hh : 0 < d.h) (per : Periodic d n c) (x y : Int)
    (mid : d.bounded = true → -(d.h:Int) ≤ y ∧ y < d.h) :
    c x (d.row (y%d.height).toNat) = c x y := by
  cases hb : d.bounded with
  | false =>
    simp only [Layout.row,Layout.height,hb,Bool.false_eq_true,if_false]
    apply per.allRows hb
    rw [Int.toNat_of_nonneg (Int.emod_nonneg y (Int.ne_of_gt (Int.natCast_pos.mpr hh))),
      Int.emod_emod]
  | true =>
    obtain ⟨a,b⟩ := mid hb
    simp only [Layout.row,Layout.height,hb,if_true,centered_read d.h y a b]

theorem represents {d : Layout} {n : Nat} {c : Config Bool}
    (hp : 0 < d.p) (hh : 0 < d.h) (ht : 0 < d.t) (hn : 0 < n)
    (pn : d.p ∣ n) (th : d.t ∣ d.h) (per : Periodic d n c) :
    Represents (rectangles d n c) c := by
  have high : 0 < d.height := by unfold Layout.height; split <;> omega
  have wide : 0 < 2*n := by omega
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with edge | side
    · unfold caps at edge
      split at edge
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at edge
        rcases edge with rfl|rfl <;> exact tile_valid hp ht _ _ _
      · cases edge
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at side
      rcases side with rfl|rfl|rfl
      · exact tile_valid hp high _ _ _
      · exact tile_valid hp high _ _ _
      · exact tile_valid wide high _ _ _
  intro x y
  have xp := Int.emod_nonneg x (Int.ne_of_gt (Int.natCast_pos.mpr hp))
  obtain ⟨⟨top,up⟩,⟨bottom,down⟩⟩ := shifted ht th y
  have west := (shifted hp pn x).1
  have east := (shifted hp pn x).2
  by_cases above : d.bounded = true ∧ y < -(d.h:Int)
  · have hb := above.1
    have a := above.2
    have b : ¬ (d.h:Int) ≤ y := by omega
    have m : ¬ -(d.h:Int) ≤ y := by omega
    simp [rectangles,caps,Layout.top,Layout.bottom,hb,Rectangle.covers,Option.all,a,b,m,
      tile_read hp ht,-Int.ofNat_toNat]
    exact per.outer hb _ _ _ _ (.inl ⟨top,a⟩)
      (by rw [Int.toNat_of_nonneg xp,Int.emod_emod]) up
  by_cases below : d.bounded = true ∧ (d.h:Int) ≤ y
  · have hb := below.1
    have a := below.2
    have b : ¬ y < -(d.h:Int) := by omega
    have m : ¬ y < (d.h:Int) := by omega
    simp [rectangles,caps,Layout.top,Layout.bottom,hb,Rectangle.covers,Option.all,a,b,m,
      tile_read hp ht,-Int.ofNat_toNat]
    exact per.outer hb _ _ _ _ (.inr ⟨bottom,a⟩)
      (by rw [Int.toNat_of_nonneg xp,Int.emod_emod]) down
  have mid : d.bounded = true → -(d.h:Int) ≤ y ∧ y < d.h := by
    intro hb
    simp only [hb,true_and] at above below
    omega
  have internal : d.top.all (· ≤ y) = true ∧ d.bottom.all (y < ·) = true := by
    cases hb : d.bounded with
    | false => simp [Layout.top,Layout.bottom,hb,Option.all]
    | true => simp [Layout.top,Layout.bottom,hb,Option.all,(mid hb).1,(mid hb).2]
  have empty : (caps d c).filter (fun r => r.covers x y) = [] := by
    cases hb : d.bounded with
    | false => simp [caps,hb]
    | true =>
      obtain ⟨lo,hi⟩ := mid hb
      simp [caps,hb,Rectangle.covers,Layout.top,Layout.bottom,Option.all,
        show ¬ y < -(d.h:Int) by omega,show ¬ (d.h:Int) ≤ y by omega]
  unfold rectangles
  rw [List.filter_append,empty,List.nil_append]
  simp only [List.filter_cons,Rectangle.covers,internal.1,internal.2,Bool.and_true,List.filter_nil]
  simp only [Option.all,Bool.true_and,Bool.and_true]
  by_cases left : x < -(n:Int)
  · simp [left,show ¬ -(n:Int) ≤ x by omega,show ¬ (n:Int) ≤ x by omega,
      tile_read hp high,row_read hh per _ y mid,-Int.ofNat_toNat]
    exact per.sides _ _ _ (.inl ⟨west.1,left⟩) west.2
  by_cases right : (n:Int) ≤ x
  · simp [left,right,show ¬ x < n by omega,tile_read hp high,row_read hh per _ y mid,-Int.ofNat_toNat]
    exact per.sides _ _ _ (.inr ⟨east.1,right⟩) east.2
  have lo : -(n:Int) ≤ x := by omega
  have hi : x < n := by omega
  simp [left,right,lo,hi,tile_read wide high,-Int.natCast_mul,centered_read n x lo hi,row_read hh per _ y mid]

private theorem reduce_mod {x z p q : Int} (h : x%q = z%q) (dvd : p ∣ q) :
    x%p = z%p := by
  rw [← Int.emod_emod_of_dvd x dvd,h,Int.emod_emod_of_dvd z dvd]

private theorem sub_mod {x z p : Int} (h : x%p = z%p) (k : Int) :
    (x-k)%p = (z-k)%p := by
  rw [Int.sub_emod,Int.sub_emod z,h]

private theorem add_mod {x z p : Int} (h : x%p = z%p) (k : Int) :
    (x+k)%p = (z+k)%p := by
  rw [Int.add_emod,Int.add_emod z,h]

private theorem mirror_mod {x z p : Int} (h : x%p = z%p) :
    (-x)%p = (-z)%p := by
  rw [← Int.zero_sub,← Int.zero_sub z,Int.sub_emod,Int.sub_emod 0 z,h]

private theorem index_eq {k : Nat} {x z : Int} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (e : x%((k+1:Nat):Int) = z%((k+1:Nat):Int)) :
    Fin.ofNat (k+1) x.toNat = Fin.ofNat (k+1) z.toNat := by
  have h := congrArg Int.toNat e
  rw [Int.toNat_emod hx (Int.natCast_nonneg _),Int.toNat_emod hz (Int.natCast_nonneg _),
    Int.toNat_natCast] at h
  exact Fin.ext h

/-- The right phase is relative to the actual end of the middle word. -/
private theorem word_eq (a : Words) {p x z : Int}
    (pl : ((a.l+1:Nat):Int) ∣ p) (pr : ((a.r+1:Nat):Int) ∣ p)
    (e : x%p = z%p)
    (far : (x ≤ 3 ∧ z ≤ 3) ∨ (4+(a.m:Int) ≤ x ∧ 4+(a.m:Int) ≤ z)) :
    a.read x = a.read z := by
  unfold Words.read
  rcases far with ⟨l,r⟩|⟨l,r⟩
  · rw [if_pos l,if_pos r]
    apply congrArg a.left
    apply index_eq (by omega) (by omega)
    rw [Int.sub_emod,Int.sub_emod 3 z,reduce_mod e pl]
  · rw [if_neg (show ¬ x ≤ 3 by omega),if_neg (show ¬ z ≤ 3 by omega),
      dif_neg (show ¬ (x-4).toNat < a.m by omega),dif_neg (show ¬ (z-4).toNat < a.m by omega)]
    rw [show (x-4).toNat-a.m = (x-4-a.m).toNat by omega,
        show (z-4).toNat-a.m = (z-4-a.m).toNat by omega]
    exact congrArg a.right (index_eq (by omega) (by omega)
      (sub_mod (sub_mod (reduce_mod e pr) 4) a.m))

private def period (s : Stamp) (P : Nat) : Nat := (s.w * (s.period * P)).toNat

private theorem period_cast (s : Stamp) {P : Nat} (hp : 0 < P) :
    (period s P : Int) = s.w * (s.period * P) := by
  exact Int.toNat_of_nonneg (Int.le_of_lt
    (Int.mul_pos s.hw (Int.mul_pos s.hp (Int.natCast_pos.mpr hp))))

private theorem period_pos (s : Stamp) {P : Nat} (hp : 0 < P) :
    0 < period s P := by
  rw [← Int.natCast_pos,period_cast s hp]
  exact Int.mul_pos s.hw (Int.mul_pos s.hp (Int.natCast_pos.mpr hp))

private def source (s : Stamp) (x : Int) := if s.mirror then -(x/s.w) else x/s.w

private theorem coordinates (s : Stamp) {P : Nat} (hp : 0 < P) {x z : Int}
    (eq : x % period s P = z % period s P) :
    residue x s.w s.hw = residue z s.w s.hw ∧
    source s x % (s.period * P) = source s z % (s.period * P) := by
  rw [period_cast s hp] at eq
  refine ⟨Subtype.ext (reduce_mod eq (Int.dvd_mul_right _ _)),?_⟩
  have div : (x/s.w) % (s.period*P) = (z/s.w) % (s.period*P) := by
    obtain ⟨m,em⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
    rw [Int.mul_assoc] at em
    rw [show x = z + s.w*(s.period*P*m) by omega,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.hw),Int.add_mul_emod_self_left]
  unfold source
  split
  · exact mirror_mod div
  · exact div

private theorem source_far (s : Stamp) (a : Words) {n : Nat}
    (cut : ((a.m : Int)+5)*s.w ≤ n) {x z : Int}
    (far : (x < -(n:Int) ∧ z < -(n:Int)) ∨ (n ≤ x ∧ n ≤ z)) :
    (source s x ≤ 2 ∧ source s z ≤ 2) ∨
      ((a.m:Int)+5 ≤ source s x ∧ (a.m:Int)+5 ≤ source s z) := by
  have left (u : Int) (l : u < -(n:Int)) : u/s.w < -((a.m:Int)+5) :=
    Int.ediv_lt_of_lt_mul s.hw (by rw [Int.neg_mul]; omega)
  have right (u : Int) (r : (n:Int) ≤ u) : (a.m:Int)+5 ≤ u/s.w :=
    Int.le_ediv_of_mul_le s.hw (Int.le_trans cut r)
  have both := far.imp (fun h => And.intro (left x h.1) (left z h.2))
    (fun h => And.intro (right x h.1) (right z h.2))
  unfold source
  split <;> omega

private theorem sides_eq (w : WindowStamp) {P : Nat} (hp : 0 < P)
    (a : Words) (pl : a.l+1 ∣ P) (pr : a.r+1 ∣ P)
    {n : Nat} (cut : ((a.m : Int)+5)*w.s.w ≤ n) (x z y : Int)
    (far : (x < -(n:Int) ∧ z < -(n:Int)) ∨ (n ≤ x ∧ n ≤ z))
    (eq : x % period w.s P = z % period w.s P) :
    w.paint a.read x y = w.paint a.read z y := by
  obtain ⟨col,idx⟩ := coordinates w.s hp eq
  have phase : residue (source w.s x) w.s.period w.s.hp =
      residue (source w.s z) w.s.period w.s.hp :=
    Subtype.ext (reduce_mod idx (Int.dvd_mul_right _ _))
  have low := source_far w.s a cut far
  have congr := reduce_mod idx (Int.dvd_mul_left _ _)
  have same {i j : Int} := word_eq a (x:=i) (z:=j) (Int.natCast_dvd_natCast.mpr pl) (Int.natCast_dvd_natCast.mpr pr)
  have l := same (sub_mod congr 1) (by omega)
  have m := same congr (by omega)
  have r := same (add_mod congr 1) (by omega)
  unfold source at phase l m r
  unfold WindowStamp.paint
  cases w.interval with
  | none => simp only [Stamp.paint,l,m,r,col,phase]
  | some t => simp only [Band.splice,Stamp.paint,l,m,r,col,phase]

private theorem repeat_eq (f : Int → Bool) (h : Int) (step : ∀ y, f (y+h) = f y)
    {y v : Int} (same : y%h = v%h) : f y = f v := by
  have shift (k : Nat) (x : Int) : f (x+h*k) = f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,← Int.add_assoc,step,ih]
  obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp same)
  have split : k = k.toNat - ((-k).toNat:Int) := by omega
  rw [split,Int.mul_sub] at hk
  rw [← shift (-k).toNat y,← shift k.toNat v,show y+h*(-k).toNat = v+h*k.toNat by omega]

private theorem level_eq (s : Stamp) {y v : Int}
    (far : (y < 0 ∧ v < 0) ∨ (2*s.h ≤ y ∧ 2*s.h ≤ v))
    (e : y%s.h = v%s.h) :
    level s.shape s.h s.hh y = level s.shape s.h s.hh v := by
  have pos := s.hh
  apply Subtype.ext
  cases s.shape with
  | repeatAll => exact e
  | strip =>
    simp only [level,dif_neg (show ¬ (0 ≤ y ∧ y < s.h) by omega),
      dif_neg (show ¬ (0 ≤ v ∧ v < s.h) by omega)]
  | tower =>
    rcases far with a|b
    · simp only [level,if_pos (show y < s.h by omega),if_pos (show v < s.h by omega)]
      exact e
    · simp only [level,if_neg (show ¬ y < s.h by omega),if_neg (show ¬ v < s.h by omega),
        dif_neg (show ¬ (s.h ≤ y ∧ y < 2*s.h) by omega),
        dif_neg (show ¬ (s.h ≤ v ∧ v < 2*s.h) by omega)]

/-- On the zero row splicing is invisible. The vertical cut also clears
both distinguished levels of a tower, leaving only periodic levels. -/
private theorem outer_eq (w : WindowStamp) {P : Nat} (hp : 0 < P)
    {x z y v : Int} (far : (y < 0 ∧ v < 0) ∨ (2*w.s.h ≤ y ∧ 2*w.s.h ≤ v))
    (hx : x % period w.s P = z % period w.s P) (hy : y%w.s.h = v%w.s.h) :
    w.paint (fun _ => false) x y = w.paint (fun _ => false) z v := by
  obtain ⟨col,idx⟩ := coordinates w.s hp hx
  have phase : residue (source w.s x) w.s.period w.s.hp =
      residue (source w.s z) w.s.period w.s.hp :=
    Subtype.ext (reduce_mod idx (Int.dvd_mul_right _ _))
  unfold source at phase
  unfold WindowStamp.paint
  cases w.interval with
  | none => simp only [Stamp.paint,phase,col,level_eq w.s far hy]
  | some t => simp only [Band.splice,ite_self,Stamp.paint,phase,col,level_eq w.s far hy]

/-- The layout is fixed before choosing the three words. The left and
right periods need only divide P. The cut may be any sufficiently large
multiple of the physical period, independent of the actual middle length. -/
theorem layout (w : WindowStamp)
    (h : Occurrence.Sparse.Repeats w ∨ PlanarRows.Exterior w.paint)
    (P : Nat) (hp : 0 < P) :
    ∃ d : Layout, 0 < d.p ∧ ∀ (a : Words) (n : Nat),
      a.l+1 ∣ P → a.r+1 ∣ P → ((a.m : Int)+5)*w.s.w ≤ n → d.p ∣ n →
      ValidPartition (rectangles d n (w.paint a.read)) (w.paint a.read) := by
  have pos := period_pos w.s hp
  have big (a : Words) {n : Nat} (cut : ((a.m : Int)+5)*w.s.w ≤ n) : 0 < n :=
    Int.natCast_pos.mp (Int.lt_of_lt_of_le (Int.mul_pos (by omega) w.s.hw) cut)
  rcases h with ⟨_,t,ht,e⟩ | ⟨lo,hi,out⟩
  · let d : Layout := ⟨period w.s P,t,1,false⟩
    refine ⟨d,pos,fun a n l r cut pn => ⟨represents pos ht (by decide : 0 < 1)
      (big a cut) pn (Nat.one_dvd _) ?_, nonempty d n _ ht (big a cut)⟩⟩
    refine ⟨sides_eq w hp a l r cut,?_,by simp [d]⟩
    intro _ x y v hy
    exact repeat_eq (w.paint a.read x) t (e a.read x) hy
  · let t := w.s.h.toNat
    let b := lo.natAbs + hi.natAbs + 2*t + 1
    let d : Layout := ⟨period w.s P,t*b,t,true⟩
    have ht : 0 < t := by have := w.s.hh; unfold t; omega
    have hb : 0 < b := by unfold b; omega
    have high : 0 < t*b := Nat.mul_pos ht hb
    have margin : b ≤ d.h := Nat.le_mul_of_pos_left b ht
    have clear : -(d.h:Int) ≤ lo ∧ hi < d.h ∧ 2*w.s.h ≤ d.h := by
      unfold b t at margin
      have := w.s.hh
      omega
    refine ⟨d,pos,fun a n l r cut pn => ⟨represents pos high ht
      (big a cut) pn (Nat.dvd_mul_right _ _) ?_, nonempty d n _ high (big a cut)⟩⟩
    refine ⟨sides_eq w hp a l r cut, by simp [d], ?_⟩
    intro _ x z y v far hx hy
    have same : y % w.s.h = v % w.s.h := by
      change y % (w.s.h.toNat:Int) = v % (w.s.h.toNat:Int) at hy
      rwa [Int.toNat_of_nonneg (Int.le_of_lt w.s.hh)] at hy
    rw [out a.read (fun _ => false) x y (by omega),out a.read (fun _ => false) z v (by omega)]
    exact outer_eq w hp (by omega) hx same

end CA.Weak.Rectangles.Window
