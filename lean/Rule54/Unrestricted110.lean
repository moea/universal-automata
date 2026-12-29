import Direct110
import DirectOccurrenceCheck
import Reduction

/-! Every nonempty Rule 110 word has a self-synchronising image in the
two-column code. Neither a clock nor a spatial alignment is supplied to
the observer. Cook's word gives the particular 28 by 9 rectangle. -/
namespace CA.Weak.Unrestricted110
open Direct110

def stamp : Stamp :=
  ⟨2,9,by decide,by decide,false,.repeatAll,1,by decide,
    fun _ b _ _ x y => pix tile b (decide (x.val = 1)) y.val⟩

theorem paint (a : Row) : stamp.paint a = layout tile a := by
  funext x y
  simp only [stamp,Stamp.paint,residue,level,layout,pix,tile,show ((9:Nat):Int) = 9 by rfl,
    Int.emod_emod,Bool.false_eq_true,ite_false]

def tiles {n : Nat} (b : Fin n → Bool) : List (Int × Int × Bool) :=
  (List.finRange n).flatMap fun i =>
    (List.range 2).flatMap fun j : Nat =>
      (List.range 9).map fun k : Nat => (2*(i.val : Int)+j,(k : Int),pix tile (b i) (j == 1) k)

theorem tiles_length {n : Nat} (b : Fin n → Bool) : (tiles b).length = n * 18 := by
  simp [tiles,List.length_flatMap,List.map_const',List.sum_replicate_nat]

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_getElem.mpr ⟨i.val,by simp,by rw [List.getElem_finRange]; rfl⟩

/-- The tested sites fill the rectangle, with no holes or additional guards. -/
theorem tile_sites {n : Nat} (b : Fin n → Bool) (x y : Int) :
    (∃ c, (x,y,c) ∈ tiles b) ↔ 0 ≤ x ∧ x < 2*(n:Int) ∧ 0 ≤ y ∧ y < 9 := by
  simp only [tiles,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨_,i,_,j,hj,k,hk,rfl,rfl,_⟩
    omega
  · rintro ⟨hx,hX,hy,hY⟩
    let i : Fin n := ⟨(x/2).toNat,by omega⟩
    exact ⟨_,i,mem_finRange i,(x%2).toNat,by omega,y.toNat,by omega,
      by dsimp [i]; omega,by omega,rfl⟩

def rectangle := tiles word

theorem size : rectangle.length = 252 := tiles_length word

/- Every single tile already forces the time parity, block boundary,
vertical phase and decoded bit. Include the right neighbour because
an off-centre candidate can straddle a block boundary. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unique1121 :
    ∀ u ∈ List.range 2, ∀ d ∈ List.range 2, ∀ y ∈ List.range 9,
    ∀ l a b z : Bool,
      (∀ j ∈ List.range 2, ∀ k ∈ List.range 9,
       (Occurrence.pair tile 1121).cell false u 0 (y+k : Nat) l a b (d+j)
       = pix tile z (j == 1) k) →
       u = 0 ∧ d = 0 ∧ y = 0 ∧ a = z := by decide +kernel

private theorem column (a : Row) (x y : Int) (u j : Nat) (hu : u < 2) (hj : j < 3) :
    iter (Rule.ofNat 1121).ca.step u (layout tile a) (2*x+j) y =
      (Occurrence.pair tile 1121).cell false u 0 y (a (x-1)) (a x) (a (x+1)) j := by
  rcases show u=0 ∨ u=1 by omega with rfl|rfl <;>
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl <;>
    simp only [Occurrence.pair,iter,Int.natCast_zero,Int.add_zero,Int.natCast_one,
      show ((2:Nat):Int) = 2 by rfl,show 2*x+2 = 2*(x+1) by omega,
      odd_left,odd_right,left,right,Int.add_sub_cancel] <;> rfl

private theorem vertical (u : Nat) (Y : Int) (k : Nat) (l a b : Bool) (j : Nat) :
    (Occurrence.pair tile 1121).cell false u 0 (Y+k) l a b j =
      (Occurrence.pair tile 1121).cell false u 0 ((Y%9).toNat+k : Nat) l a b j := by
  rw [Int.natCast_add,Int.toNat_of_nonneg (show 0 ≤ Y%9 by omega)]
  have e (z : Int) :
      (Occurrence.pair tile 1121).cell false u 0 (z%9) l a b j =
        (Occurrence.pair tile 1121).cell false u 0 z l a b j := by
    simp only [Occurrence.pair,PairTile.half,pix,tile,show ((9:Nat):Int) = 9 by rfl,
      Int.emod_emod,Int.emod_add_emod,Int.emod_sub_emod]
  rw [←e (Y+k),←e (Y%9+k), Int.emod_add_emod]

private theorem rounds (a : Row) (k : Nat) :
    iter (Rule.ofNat 1121).ca.step (2*k) (layout tile a) =
      layout tile (iter rule110 k a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,iter_add]
    change iter _ (2*k) ((Rule.ofNat 1121).ca.step ((Rule.ofNat 1121).ca.step _)) = _
    rw [two valid,ih]
    rfl

/-- A match at a specified spacetime point forces the time parity and
both spatial residues. The decoded bits occur at the corresponding site. -/
theorem aligned_word {n : Nat} (pos : 0 < n) (b : Fin n → Bool) (a : Row) (t : Nat) (X Y : Int) :
    (∀ p ∈ tiles b, iter (Rule.ofNat 1121).ca.step t (stamp.paint a) (X+p.1) (Y+p.2.1) = p.2.2) ↔
    t % 2 = 0 ∧ X % 2 = 0 ∧ Y % 9 = 0 ∧
      ∀ i : Fin n, iter rule110 (t/2) a (X/2+i.val) = b i := by
  simp only [paint,tiles,List.forall_mem_flatMap,List.forall_mem_map,mem_finRange,
    true_implies,←Int.add_assoc]
  refine ⟨fun h => ?_,?_⟩
  · have decoded (i : Fin n) : t%2 = 0 ∧ (X%2).toNat = 0 ∧ (Y%9).toNat = 0 ∧
        iter rule110 (t/2) a (X/2+i.val) = b i := by
      let a' := iter rule110 (t/2) a
      let x := X/2+i.val
      apply unique1121 (t%2) (by simp; omega) (X%2).toNat (by simp; omega)
        (Y%9).toNat (by simp; omega) (a' (x-1)) (a' x) (a' (x+1)) (b i)
      intro j hj k hk
      have f := h i j hj k hk
      rw [List.mem_range] at hj
      rw [show t = 2*(t/2)+t%2 by omega,iter_add,rounds,
        show X+2*(i.val:Int)+j = 2*x+↑((X%2).toNat+j) by unfold x; omega,
        column _ _ _ _ _ (by omega) (by omega),vertical] at f
      exact f
    obtain ⟨ht,hx,hy,_⟩ := decoded ⟨0,pos⟩
    exact ⟨ht,by omega,by omega,fun i => (decoded i).2.2.2⟩
  · rintro ⟨ht,hx,hy,h⟩ i j hj k _
    rw [show t = 2*(t/2) by omega,rounds,show X = 2*(X/2) by omega,←Int.mul_add]
    have row (z c : Bool) : pix tile z c (Y+k) = pix tile z c k := by
      simp only [pix,tile,show ((9:Nat):Int) = 9 by rfl,show (Y+k)%9 = k%9 by omega]
    rw [List.mem_range] at hj
    rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> simp [left,right,row,h]

def occursWord {n : Nat} (b : Fin n → Bool) (a : Row) : Prop :=
  ∃ (k : Nat) (i : Int), ∀ j : Fin n, iter rule110 k a (i+j.val) = b j

theorem detects_word {n : Nat} (pos : 0 < n) (b : Fin n → Bool) (a : Row) :
    occursWord b a ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ tiles b,
      iter (Rule.ofNat 1121).ca.step t (stamp.paint a) (X+p.1) (Y+p.2.1) = p.2.2 := by
  simp only [aligned_word pos]
  constructor
  · rintro ⟨t,X,h⟩
    exact ⟨2*t,2*X,0,by omega,by omega,rfl,by simpa using h⟩
  · rintro ⟨t,X,Y,_,_,_,h⟩
    exact ⟨t/2,X/2,h⟩

private theorem flip_match (r : Rule) (s : Stamp) (a : Row) (l : List (Int × Int × Bool))
    (t : Nat) (X Y : Int) :
    (∀ p ∈ l.map (fun p => (p.1,p.2.1,!p.2.2)),
      iter r.exch.ca.step t (s.flip.paint a) (X+p.1) (Y+p.2.1) = p.2.2) ↔
    (∀ p ∈ l, iter r.ca.step t (s.paint a) (X+p.1) (Y+p.2.1) = p.2.2) := by
  have e : s.flip.paint a = neg (s.paint a) := rfl
  have flip (u v : Bool) : (!u) = (!v) ↔ u = v := by cases u <;> cases v <;> decide
  simp only [List.forall_mem_map,e,Rule.iter_exch,neg,flip]

theorem aligned_word_exchange {n : Nat} (pos : 0 < n) (b : Fin n → Bool) (a : Row)
    (t : Nat) (X Y : Int) :
    (∀ p ∈ (tiles b).map (fun p => (p.1,p.2.1,!p.2.2)),
      iter (Rule.ofNat 1949).ca.step t (stamp.flip.paint a) (X+p.1) (Y+p.2.1) = p.2.2) ↔
    t % 2 = 0 ∧ X % 2 = 0 ∧ Y % 9 = 0 ∧
      ∀ i : Fin n, iter rule110 (t/2) a (X/2+i.val) = b i := by
  rw [←Direct110.exchange,flip_match,aligned_word pos]

theorem detects_word_exchange {n : Nat} (pos : 0 < n) (b : Fin n → Bool) (a : Row) :
    occursWord b a ↔ ∃ (t : Nat) (X Y : Int),
      ∀ p ∈ (tiles b).map (fun p => (p.1,p.2.1,!p.2.2)),
        iter (Rule.ofNat 1949).ca.step t (stamp.flip.paint a) (X+p.1) (Y+p.2.1) = p.2.2 := by
  simpa only [←Direct110.exchange,flip_match] using detects_word pos b a

theorem detects (a : Row) :
    occurs a ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ rectangle,
      iter (Rule.ofNat 1121).ca.step t (stamp.paint a) (X+p.1) (Y+p.2.1) = p.2.2 :=
  detects_word (by decide) word a

/-- A single counter program and a fixed list of coloured offsets work
for every machine input and every successful output of the program. -/
def supports (r : Rule) : Prop :=
  ∃ (p : Code) (s : Stamp) (l : List (Int × Int × Bool)), l.length = 252 ∧
    ∀ z : Instance, (∃ t w, run p z t = some w) ∧ ∀ t w, run p z t = some w →
      (z.halts ↔ ∃ (k : Nat) (X Y : Int), ∀ a ∈ l,
        iter r.ca.step k (s.paint w.read) (X+a.1) (Y+a.2.1) = a.2.2)

theorem supports.exchange {r : Rule} (h : supports r) : supports r.exch := by
  obtain ⟨p,s,l,len,h⟩ := h
  refine ⟨p,s.flip,l.map (fun a => (a.1,a.2.1,!a.2.2)),by rw [List.length_map,len],
    fun z => ⟨(h z).1,fun t w hw => ?_⟩⟩
  simpa only [flip_match] using (h z).2 t w hw

theorem representative (cook : Cook) : supports (Rule.ofNat 1121) := by
  obtain ⟨p,h⟩ := cook
  exact ⟨p,stamp,rectangle,size,fun z => ⟨(h z).1,fun t w hw =>
    ((h z).2 t w hw).trans (detects w.read)⟩⟩

theorem exchanged (cook : Cook) : supports (Rule.ofNat 1121).exch :=
  (representative cook).exchange

theorem unrestricted (cook : Cook) :
    supports (Rule.ofNat 1121) ∧ supports (Rule.ofNat 1949) :=
  ⟨representative cook,Direct110.exchange ▸ exchanged cook⟩

end CA.Weak.Unrestricted110
