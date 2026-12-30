import GridCarry

/-! Testing an affine grid against a finite automaton reading low bits first.
A vertex stores a state and a signed carry. The search expands each reachable
vertex at most once. The finite lists justifying its fuel occur only in proofs. -/
namespace CA.GridCarry

namespace DigitSearch

variable {S : Type}

private def advance (next : S → Int → Int → Nat → S) (v : S × V) (d : V) : S × V :=
  let x := v.2.x + d.x
  let y := v.2.y + d.y
  let t := v.2.t + d.t
  (next v.1 (x%2) (y%2) (t%2).toNat, ⟨x/2,y/2,t/2⟩)

private def finish (last : S → Int → Int → Nat → Bool) (v : S × V) :=
  decide (0 ≤ v.2.t) && last v.1 v.2.x v.2.y v.2.t.toNat

private def search [DecidableEq S] (next : S → Int → Int → Nat → S)
    (last : S → Int → Int → Nat → Bool) (ds : List V) :
    Nat → List (S × V) → List (S × V) → Bool
  | 0, _, _ => false
  | _+1, _, [] => false
  | fuel+1, seen, v::todo =>
    if v ∈ seen then search next last ds fuel seen todo else
    if finish last v then true else
    search next last ds fuel (v::seen) (ds.map (advance next v) ++ todo)

private structure Valid (next : S → Int → Int → Nat → S)
    (last : S → Int → Int → Nat → Bool) (P : S → Int → Int → Nat → Prop)
    (ok : S → Prop) : Prop where
  closed : ∀ a, ok a → ∀ i j : Int, ∀ k : Nat, 0 ≤ i → i ≤ 1 → 0 ≤ j → j ≤ 1 →
    k ≤ 1 → ok (next a i j k)
  end_iff : ∀ a, ok a → ∀ x y t, last a x y t = true ↔ P a x y t
  step : ∀ a, ok a → ∀ i j : Int, ∀ k : Nat, 0 ≤ i → i ≤ 1 → 0 ≤ j → j ≤ 1 →
    k ≤ 1 → ∀ x y t, P (next a i j k) x y t ↔ P a (2*x+i) (2*y+j) (2*t+k)

private def hit (P : S → Int → Int → Nat → Prop) (v : S × V) (r : V) :=
  0 ≤ v.2.t + r.t ∧ P v.1 (v.2.x + r.x) (v.2.y + r.y) (v.2.t + r.t).toNat

private def wins (P : S → Int → Int → Nat → Prop) (vs : List V) (v : S × V) :=
  ∃ r, Span vs r ∧ hit P v r

variable {next : S → Int → Int → Nat → S} {last : S → Int → Int → Nat → Bool}
  {P : S → Int → Int → Nat → Prop} {ok : S → Prop}

private theorem average {a b : Int} {n : Nat} (ha : a.natAbs ≤ n) (hb : b.natAbs ≤ n) :
    ((a+b)/2).natAbs ≤ n := by omega

private theorem advance_size {v : S × V} {d : V} {n : Nat}
    (hv : size v.2 ≤ n) (hd : size d ≤ n) : size (advance next v d).2 ≤ n := by
  simp only [size,advance,Nat.max_le] at hv hd ⊢
  exact ⟨average hv.1 hd.1,average hv.2.1 hd.2.1,average hv.2.2 hd.2.2⟩

variable (laws : Valid next last P ok)
include laws

private theorem advance_ok {v : S × V} (hv : ok v.1) (d : V) :
    ok (advance next v d).1 := by
  exact laws.closed _ hv _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem finish_iff {v : S × V} (hv : ok v.1) :
    finish last v = true ↔ hit P v zero := by
  simp [finish,hit,zero,laws.end_iff _ hv]

private theorem hit_advance {v : S × V} (hv : ok v.1) (d r : V) :
    hit P (advance next v d) r ↔ hit P v (shift r 2 d) := by
  simp only [hit,advance,shift]
  rw [laws.step _ hv _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨by omega,?_⟩
    refine Eq.mp ?_ h; congr 1 <;> omega
  · rintro ⟨ht,h⟩
    refine ⟨by omega,?_⟩
    refine Eq.mp ?_ h; congr 1 <;> omega

variable [DecidableEq S] {vs : List V}

private theorem sound {seen todo : List (S × V)} {fuel : Nat}
    (good : ∀ v ∈ todo, ok v.1)
    (yes : search next last (digits vs) fuel seen todo = true) :
    ∃ v ∈ todo, wins P vs v := by
  induction fuel generalizing seen todo with
  | zero => contradiction
  | succ fuel ih =>
    cases todo with
    | nil => contradiction
    | cons v todo =>
      have hv := good v (by simp)
      have gt : ∀ w ∈ todo, ok w.1 := fun w m => good w (by simp [m])
      rw [search] at yes
      split at yes
      · obtain ⟨w,m,h⟩ := ih gt yes
        exact ⟨w,by simp [m],h⟩
      split at yes
      next done =>
        exact ⟨v,by simp,zero,⟨0,trivial_rep _⟩,(finish_iff laws hv).mp done⟩
      next =>
        have good' : ∀ w ∈ (digits vs).map (advance next v) ++ todo, ok w.1 := by
          intro w m
          rcases List.mem_append.mp m with m|m
          · obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
            exact advance_ok laws hv d
          exact gt w m
        obtain ⟨w,m,h⟩ := ih good' yes
        rcases List.mem_append.mp m with m|m
        · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m
          obtain ⟨r,hr,h⟩ := h
          exact ⟨v,by simp,_,high hd hr,(hit_advance laws hv d r).mp h⟩
        exact ⟨w,by simp [m],h⟩

/-- Every expanded vertex rejected its carry and has all its successors
either expanded or waiting on the worklist. -/
private def explored (next : S → Int → Int → Nat → S)
    (last : S → Int → Int → Nat → Bool) (ds : List V) (seen todo : List (S × V)) :=
  ∀ v ∈ seen, finish last v ≠ true ∧
    ∀ d ∈ ds, advance next v d ∈ seen ∨ advance next v d ∈ todo

omit [DecidableEq S] in
/-- When the worklist empties, a putative witness can be followed inside
the explored set until all its coefficients vanish, a contradiction. -/
private theorem exhausted {seen : List (S × V)}
    (inv : explored next last (digits vs) seen [])
    {v : S × V} (hv : ok v.1) (m : v ∈ seen) : ¬wins P vs v := by
  rintro ⟨r,⟨b,hr⟩,h⟩
  induction b using Nat.strongRecOn generalizing v r with
  | ind b ih =>
    obtain ⟨fail,edges⟩ := inv v m
    by_cases hb : b = 0
    · subst b
      rw [empty_bits hr] at h
      exact fail ((finish_iff laws hv).mpr h)
    obtain ⟨d,hd,r',hr',rfl⟩ := low hr
    have m' : advance next v d ∈ seen := by simpa using edges d hd
    exact ih (b/2) (by omega) (advance_ok laws hv d) m' r'
      ((hit_advance laws hv d r').mpr h) hr'

/-- Each new vertex consumes one element of the proof-only pool and inserts
one work item per digit. Skipping a repeated vertex consumes just one item. -/
private theorem failure {n : Nat} (bound : radius (digits vs) ≤ n)
    {fuel : Nat} (pool seen todo : List (S × V))
    (len : pool.length * (digits vs).length + todo.length ≤ fuel)
    (cover : ∀ v : S × V, ok v.1 → size v.2 ≤ n → v ∉ seen → v ∈ pool)
    (good : ∀ v ∈ todo, ok v.1 ∧ size v.2 ≤ n)
    (inv : explored next last (digits vs) seen todo)
    (no : search next last (digits vs) fuel seen todo = false) :
    ∀ v : S × V, ok v.1 → v ∈ seen ∨ v ∈ todo → ¬wins P vs v := by
  induction fuel generalizing pool seen todo with
  | zero =>
    have et : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst todo
    intro v hv m
    exact exhausted laws inv hv (by simpa using m)
  | succ fuel ih =>
    cases todo with
    | nil =>
      intro v hv m
      exact exhausted laws inv hv (by simpa using m)
    | cons v todo =>
      obtain ⟨hv,sv⟩ := good v (by simp)
      simp only [List.length_cons] at len
      rw [search] at no
      split at no
      next old =>
        have keep : ∀ w : S × V, w ∈ seen ∨ w ∈ v::todo → w ∈ seen ∨ w ∈ todo := by
          intro w h
          rcases h with m|m
          · exact .inl m
          rcases List.mem_cons.mp m with rfl|m
          · exact .inl old
          exact .inr m
        have inv' : explored next last (digits vs) seen todo := by
          intro w m
          exact ⟨(inv w m).1,fun d hd => keep _ ((inv w m).2 d hd)⟩
        intro w hw m
        exact ih pool seen todo (by omega) cover
          (fun a ma => good a (by simp [ma])) inv' no w hw (keep _ m)
      next fresh =>
        split at no
        · contradiction
        next fail =>
          let todo' := (digits vs).map (advance next v) ++ todo
          have keep : ∀ w : S × V, w ∈ seen ∨ w ∈ v::todo → w ∈ v::seen ∨ w ∈ todo' := by
            intro w h
            rcases h with m|m
            · exact .inl (by simp [m])
            rcases List.mem_cons.mp m with rfl|m
            · exact .inl (by simp)
            exact .inr (List.mem_append.mpr (.inr m))
          intro w hw m
          refine ih (pool.erase v) (v::seen) todo' ?_ ?_ ?_ ?_ no w hw (keep _ m)
          · have mem := cover v hv sv fresh
            have pos := List.length_pos_of_mem mem
            simp only [List.length_erase_of_mem mem,todo',List.length_append,List.length_map]
            rw [show pool.length = pool.length - 1 + 1 by omega,Nat.add_mul,Nat.one_mul] at len
            omega
          · intro a ha sa ma
            simp only [List.mem_cons,not_or] at ma
            exact (List.mem_erase_of_ne ma.1).mpr (cover a ha sa ma.2)
          · intro a ma
            rcases List.mem_append.mp ma with ma|ma
            · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ma
              exact ⟨advance_ok laws hv d,advance_size sv (Nat.le_trans (small hd) bound)⟩
            exact good _ (by simp [ma])
          · intro a ma
            rcases List.mem_cons.mp ma with rfl|ma
            · exact ⟨fail,fun d hd =>
                .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨d,hd,rfl⟩)))⟩
            exact ⟨(inv a ma).1,fun d hd => keep _ ((inv a ma).2 d hd)⟩

omit laws [DecidableEq S] in
private theorem product_length (pool : List S) (n : Nat) :
    (pool.flatMap fun a => (cube n).map (Prod.mk a)).length = pool.length * (2*n+1)^3 := by
  induction pool with
  | nil => simp
  | cons a pool ih => simp [ih,cube_length,Nat.add_mul,Nat.add_comm]

omit laws [DecidableEq S] in
private theorem grid_iff (s : S) (g : Grid) :
    wins P (signed g.generators) (s,g.base) ↔
    ∃ (t : Nat) (x y : Int), g.atPoint x y t ∧ P s x y t := by
  simp only [wins,signed_iff,hit,Grid.atPoint]
  constructor
  · rintro ⟨r,hr,ht,h⟩
    refine ⟨_,_,_,?_,h⟩
    refine Eq.mpr (congrArg (lattice g.generators) ?_) hr
    cases r; dsimp at ht ⊢
    congr 1 <;> omega
  · rintro ⟨t,x,y,m,h⟩
    refine ⟨_,m,by dsimp; omega,?_⟩
    dsimp
    refine Eq.mp ?_ h; congr 1 <;> omega

end DigitSearch

open DigitSearch

/-- Search a grid for a point of nonnegative time accepted by an automaton
with at most `bound` admissible states. At any vertex one can stop reading
digits and evaluate the residual predicate at the current carry. -/
def acceptsGrid {S : Type} [DecidableEq S] (bound : Nat)
    (next : S → Int → Int → Nat → S) (last : S → Int → Int → Nat → Bool)
    (s : S) (g : Grid) : Bool :=
  let ds := digits (signed g.generators)
  let n := max (size g.base) (radius ds)
  DigitSearch.search next last ds (bound * (2*n+1)^3 * ds.length + 1) [] [(s,g.base)]

theorem acceptsGrid_iff {S : Type} [DecidableEq S] (bound : Nat)
    (next : S → Int → Int → Nat → S) (last : S → Int → Int → Nat → Bool)
    (s : S) (g : Grid) (P : S → Int → Int → Nat → Prop) (ok : S → Prop) (pool : List S)
    (len : pool.length ≤ bound) (cover : ∀ a, ok a → a ∈ pool)
    (closed : ∀ a, ok a → ∀ i j : Int, ∀ k : Nat, 0 ≤ i → i ≤ 1 → 0 ≤ j → j ≤ 1 →
      k ≤ 1 → ok (next a i j k))
    (start : ok s) (end_iff : ∀ a, ok a → ∀ x y t, last a x y t = true ↔ P a x y t)
    (step : ∀ a, ok a → ∀ i j : Int, ∀ k : Nat, 0 ≤ i → i ≤ 1 → 0 ≤ j → j ≤ 1 →
      k ≤ 1 → ∀ x y t, P (next a i j k) x y t ↔ P a (2*x+i) (2*y+j) (2*t+k)) :
    acceptsGrid bound next last s g = true ↔
    ∃ (t : Nat) (x y : Int), g.atPoint x y t ∧ P s x y t := by
  have laws : Valid next last P ok := ⟨closed,end_iff,step⟩
  rw [← grid_iff]
  unfold acceptsGrid
  let vs := signed g.generators
  let n := max (size g.base) (radius (digits vs))
  constructor
  · intro yes
    obtain ⟨v,hv,h⟩ := DigitSearch.sound laws (vs := vs) (todo := [(s,g.base)])
      (by simpa using start) yes
    rw [List.mem_singleton.mp hv] at h
    exact h
  · intro h
    rw [← Bool.not_eq_false]
    intro no
    refine DigitSearch.failure laws (vs := vs) (n := n) (Nat.le_max_right _ _)
      (pool.flatMap fun a => (cube n).map (Prod.mk a)) [] [(s,g.base)] ?_ ?_ ?_ ?_
      no _ start (by simp) h
    · rw [product_length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ len)) _
    · intro v hv sv _
      exact List.mem_flatMap.mpr ⟨v.1,cover _ hv,List.mem_map.mpr ⟨v.2,cube_mem sv,rfl⟩⟩
    · intro v m
      rw [List.mem_singleton.mp m]
      exact ⟨start,Nat.le_max_left _ _⟩
    · simp [explored]

end CA.GridCarry
