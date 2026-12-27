import Words

/-! Disjoint pieces can be added at their respective offsets. Compare the entire before and after windows using the injective packed encoding. -/
namespace Replay
open Rule54 Rule54.HashLife Rule54Lean.Manifest
abbrev Pieces := List (Int × Short)
def shrink (p : Parts) : Pieces := p.map (fun z => (z.1,short z.2))
def clean (lo hi : Int) : Pieces → Bool
  | [] => true
  | (a,w)::ps => decide (lo ≤ a ∧ a+(w.len:Int) ≤ hi) &&
      ps.all (fun z => decide (a+(w.len:Int) ≤ z.1 ∨ z.1+(z.2.len:Int) ≤ a)) && clean lo hi ps

def joinParts (lo : Int) : Pieces → Nat
  | [] => 0
  | (a,w)::ps => glue (a-lo).toNat (joinParts lo ps) w.val

theorem clean_ok (lo hi : Int) (p : Parts) (hc : clean lo hi (shrink p) = true) :
    bounds lo hi p = true ∧
    ∀ n : Nat, lo+n = hi →
      total (fun i => digit (paint p i)) lo n = joinParts lo (shrink p) := by
  induction p with
  | nil =>
    refine ⟨rfl,fun n _ => tzero _ _ _ (by intros; rw [paint]; rfl)⟩
  | cons e p ih =>
    obtain ⟨a,w⟩ := e
    change clean lo hi ((a,short w)::shrink p) = true at hc
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    obtain ⟨⟨⟨ha,hb⟩,sep⟩,tail⟩ := hc
    change a+(w.length:Int) ≤ hi at hb
    obtain ⟨bd,eq⟩ := ih tail
    refine ⟨?_,?_⟩
    · simp only [bounds,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨ha,hb⟩,bd⟩
    intro n hn
    have split : (fun j => digit (paint ((a,w)::p) j)) =
        fun j => digit (paint p j) + single a w j := by
      funext j
      rw [paint]
      split
      · rename_i h
        have out : paint p j = 13 := by
          suffices hyp : ∀ s : Parts, (∀ z ∈ s, z.1+(z.2.length:Int) ≤ j ∨ j < z.1) →
              paint s j = 13 by
            apply hyp; intro z hz
            have m := sep (z.1, short z.2) (List.mem_map.mpr ⟨z,hz,rfl⟩)
            simp only [short] at m
            omega
          intro s
          induction s with
          | nil => intros; rfl
          | cons b s ih =>
            intro hp
            have e := hp b (by simp)
            rw [paint,if_neg (by omega)]
            exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
        rw [out,show digit 13=0 by rfl,Nat.zero_add,single,if_pos h.1]
      · rename_i h
        by_cases hz : a≤j
        · rw [singleEnd _ _ _ (by omega),Nat.add_zero]
        · rw [single,if_neg hz,Nat.add_zero]
    rw [split,tsum,eq n hn,single_total a lo w n ha (by omega)]
    change _ = glue _ (joinParts lo (shrink p)) (digits digit w)
    rw [glue_eq]

structure Small where
  time : Nat
  before : Pieces
  after : Pieces

def reduce (f : Fixture) : Small := ⟨f.ticks,shrink f.before,shrink f.after⟩

def check (k : Nat) (a b c d x y : Tree) (s : Small) : Bool :=
  let t := (Nat.shiftLeft 1 k : Nat)
  let i : Int := t
  s.time == t && clean (-i) i s.before && clean (-(i+i)) (i+i) s.after &&
  value (k+1) a == 0 && value (k+1) d == 0 &&
  value (k+1) b == joinParts (-i) s.before && value (k+1) c == joinParts (-i) s.before &&
  glue (t+t) (value (k+1) x) (value (k+1) y) == joinParts (-(i+i)) s.after

theorem sound (k : Nat) (a b c d x y : Tree) (f : Fixture)
    (hl : J k a b x) (hr : J k c d y)
    (ok : check k a b c d x y (reduce f) = true) : f.Valid := by
  have pow : Nat.shiftLeft 1 k = HashLife.ticks k := by
    change 1 <<< k = _
    rw [Nat.shiftLeft_eq,Nat.one_mul,ticks_pow]
  simp only [check,reduce,pow,←span_ticks,Bool.and_eq_true,beq_iff_eq,value_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨time,hb⟩,ha⟩,e1⟩,e2⟩,e3⟩,e4⟩,out⟩ := ok
  obtain ⟨before,bin⟩ := clean_ok _ _ _ hb
  obtain ⟨after,bout⟩ := clean_ok _ _ _ ha
  have st := span_ticks k
  have sm : HashLife.ticks (k+1) = HashLife.ticks k + HashLife.ticks k := rfl
  have sp : span (k+1) = span k + span k := rfl
  have hp := span_pos k
  have edge (t : Tree) (h : packed (k+1) (read (k+1) t) = 0) (lo : Int)
      (hlo : lo + span (k+1) ≤ -span k ∨ span k ≤ lo) :
      window (paint f.before) lo (k+1) = read (k+1) t := by
    apply packed_inj
    rw [h,pack_window]
    apply tzero
    intro j hj hj'
    rw [exterior before (j:=j) (by omega)]; rfl
  have mid (t : Tree) (h : packed (k+1) (read (k+1) t) = joinParts (-span k) (shrink f.before)) :
      window (paint f.before) (-span k) (k+1) = read (k+1) t := by
    apply packed_inj
    rw [h,pack_window,bin _ (by omega)]
  have post : window (paint f.after) (-(span k+span k)) (k+2) =
      (read (k+1) x, read (k+1) y) := by
    apply packed_inj
    rw [pack_window,bout _ (by rw [HashLife.ticks]; omega),packed,sm]
    exact out.symm
  rw [window,sp,show -(span k+span k)+(span k+span k)=0 by omega] at post
  obtain ⟨px,py⟩ := Prod.mk.inj post
  apply checked_fixture k f time before after hp
  · rw [window,edge a e1 _ (by omega),show -(span k+span k+span k)+span (k+1) = -span k by omega,mid b e3,px]
    exact hl
  · rw [window,mid c e4,edge d e2 _ (by omega),py]
    exact hr
end Replay
