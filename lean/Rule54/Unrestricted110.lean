import Direct110
import DirectOccurrenceCheck
import Reduction

/-! The complete 28 by 9 image of Cook's word synchronises itself on
the two-column Rule 110 code. No observation clock, origin or vertical
alignment is supplied to the observer. -/
namespace CA.Weak.Unrestricted110
open Direct110

def stamp : Stamp :=
  ⟨2,9,by decide,by decide,false,.repeatAll,1,by decide,
    fun _ b _ _ x y => pix tile b (decide (x.val = 1)) y.val⟩

theorem paint (a : Row) : stamp.paint a = layout tile a := by
  funext x y
  simp only [stamp,Stamp.paint,residue,level,layout,pix,tile,show ((9:Nat):Int) = 9 by rfl,
    Int.emod_emod,Bool.false_eq_true,ite_false]

def rectangle : List (Int × Int × Bool) :=
  (List.finRange 14).flatMap fun i =>
    (List.range 2).flatMap fun j : Nat =>
      (List.range 9).map fun k : Nat => (2*(i.val : Int)+j,(k : Int),pix tile (word i) (j == 1) k)

set_option maxRecDepth 50000 in
theorem size : rectangle.length = 252 := by decide +kernel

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

theorem detects (a : Row) :
    occurs a ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ rectangle,
      iter (Rule.ofNat 1121).ca.step t (stamp.paint a) (X+p.1) (Y+p.2.1) = p.2.2 := by
  have mem : ∀ i : Fin 14, i ∈ List.finRange 14 := by decide
  simp only [paint,rectangle,List.forall_mem_flatMap,List.forall_mem_map,mem,
    true_implies,←Int.add_assoc]
  constructor
  · rintro ⟨t,X,h⟩
    refine ⟨2*t,2*X,0,fun i j hj k _ => ?_⟩
    rw [rounds,←Int.mul_add,Int.zero_add]
    rw [List.mem_range] at hj
    rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> simp [left,right,h]
  · rintro ⟨t,X,Y,h⟩
    refine ⟨t/2,X/2,fun i => ?_⟩
    let a' := iter rule110 (t/2) a
    let x := X/2+i.val
    refine (unique1121 (t%2) (by simp; omega) (X%2).toNat (by simp; omega)
      (Y%9).toNat (by simp; omega) (a' (x-1)) (a' x) (a' (x+1)) (word i) ?_).2.2.2
    intro j hj k hk
    have f := h i j hj k hk
    rw [List.mem_range] at hj
    rw [show t = 2*(t/2)+t%2 by omega,iter_add,rounds,
      show X+2*(i.val:Int)+j = 2*x+↑((X%2).toNat+j) by unfold x; omega,
      column _ _ _ _ _ (by omega) (by omega),vertical] at f
    exact f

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
  have e : s.flip.paint w.read = neg (s.paint w.read) := rfl
  have flip (b c : Bool) : (!b) = (!c) ↔ b = c := by cases b <;> cases c <;> decide
  simpa only [List.forall_mem_map,e,Rule.iter_exch,neg,flip] using (h z).2 t w hw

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
