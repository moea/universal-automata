import Init

/-! Solving three simultaneous linear equations in nonnegative integers.
Each transition reads one low bit of every coefficient. The residual right
hand side stays in a finite cube, so a branch may stop at a repeated carry. -/
namespace CA.GridCarry

structure V where
  x : Int
  y : Int
  t : Int
  deriving DecidableEq, Repr

def zero : V := ⟨0,0,0⟩

def shift (v : V) (k : Int) (r : V) : V :=
  ⟨k*v.x+r.x, k*v.y+r.y, k*v.t+r.t⟩

/-- One coefficient per column, all at most b. -/
def Rep (b : Nat) : List V → V → Prop
  | [], q => q = zero
  | v::vs, q => ∃ (k : Nat) (r : V), k ≤ b ∧ Rep b vs r ∧ q = shift v k r

def Span (vs : List V) (q : V) := ∃ b, Rep b vs q

private theorem grow {b c : Nat} (le : b ≤ c) {vs : List V} {q : V}
    (h : Rep b vs q) : Rep c vs q := by
  induction vs generalizing q with
  | nil => exact h
  | cons v vs ih =>
    obtain ⟨k,r,hk,hr,e⟩ := h
    exact ⟨k,r,Nat.le_trans hk le,ih hr,e⟩

theorem cons (v : V) (vs : List V) (q : V) :
    Span (v::vs) q ↔ ∃ (k : Nat) (r : V), Span vs r ∧ q = shift v k r := by
  constructor
  · rintro ⟨b,k,r,_,h,e⟩
    exact ⟨k,r,⟨b,h⟩,e⟩
  · rintro ⟨k,r,⟨b,h⟩,e⟩
    exact ⟨max k b,k,r,by omega,grow (by omega) h,e⟩

private theorem trivial_rep (vs : List V) : Rep 0 vs zero := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact ⟨0,zero,by decide,ih,by simp [shift,zero]⟩

private theorem empty_bits {vs : List V} {q : V} (h : Rep 0 vs q) : q = zero := by
  induction vs generalizing q with
  | nil => exact h
  | cons v vs ih =>
    obtain ⟨k,r,hk,hr,e⟩ := h
    rw [e,ih hr,show k = 0 by omega]
    simp [shift,zero]

/-- Different bit choices can produce the same transition, especially
for zero strides or dependent grid generators. Search each only once. -/
private def merge : List V → List V → List V
  | [], ys => ys
  | x::xs, ys => merge xs (if x ∈ ys then ys else x::ys)

private theorem mem_merge (x : V) (xs ys : List V) :
    x ∈ merge xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons a xs ih =>
    rw [merge,ih,List.mem_cons]
    split
    next m =>
      constructor
      · exact fun h => h.imp_left Or.inr
      · rintro ((rfl|h)|h)
        · exact .inr m
        · exact .inl h
        · exact .inr h
    · simp only [List.mem_cons]
      exact ⟨fun h => by rcases h with h|(h|h) <;> simp [h],
        fun h => by rcases h with (h|h)|h <;> simp [h]⟩

def digits : List V → List V
  | [] => [zero]
  | v::vs =>
    let ds := digits vs
    merge ds (ds.map (shift v 1))

private theorem digits_cons {v d : V} {vs : List V} :
    d ∈ digits (v::vs) ↔ ∃ (a : Nat) (e : V),
      a ≤ 1 ∧ e ∈ digits vs ∧ d = shift v a e := by
  simp only [digits,mem_merge,List.mem_map]
  constructor
  · rintro (h|⟨e,h,rfl⟩)
    · exact ⟨0,d,by decide,h,by simp [shift]⟩
    · exact ⟨1,e,by decide,h,rfl⟩
  · rintro ⟨a,e,ha,h,rfl⟩
    rcases show a = 0 ∨ a = 1 by omega with rfl|rfl
    · left; simpa [shift] using h
    · exact .inr ⟨e,h,rfl⟩

private theorem regroup (v e r : V) (a k : Nat) :
    shift v (↑(a+2*k : Nat)) (shift r 2 e) =
      shift (shift v k r) 2 (shift v a e) := by
  simp only [shift,Int.natCast_add,Int.natCast_mul,Int.natCast_succ,Int.natCast_zero,Int.add_mul,Int.mul_assoc]
  congr 1 <;> omega

private theorem low {b : Nat} {vs : List V} {q : V} (h : Rep b vs q) :
    ∃ d ∈ digits vs, ∃ r, Rep (b/2) vs r ∧ q = shift r 2 d := by
  induction vs generalizing q with
  | nil =>
    exact ⟨zero,by simp [digits],zero,rfl,h⟩
  | cons v vs ih =>
    obtain ⟨k,s,hk,hs,rfl⟩ := h
    obtain ⟨e,he,r,hr,rfl⟩ := ih hs
    refine ⟨shift v (↑(k%2 : Nat)) e,digits_cons.mpr ⟨k%2,e,by omega,he,rfl⟩,
      shift v (↑(k/2 : Nat)) r,⟨k/2,r,by omega,hr,rfl⟩,?_⟩
    rw [← regroup,show k%2+2*(k/2) = k by omega]

private theorem high {vs : List V} {d r : V} (hd : d ∈ digits vs) (hr : Span vs r) :
    Span vs (shift r 2 d) := by
  induction vs generalizing d r with
  | nil =>
    obtain ⟨b,h⟩ := hr
    simp [digits] at hd
    rw [hd,show r = zero from h]
    exact ⟨0,rfl⟩
  | cons v vs ih =>
    obtain ⟨a,e,_,he,rfl⟩ := digits_cons.mp hd
    obtain ⟨k,s,hs,rfl⟩ := (cons ..).mp hr
    exact (cons ..).mpr ⟨a+2*k,_,ih he hs,(regroup ..).symm⟩

def half (q d : V) : V := ⟨(q.x-d.x)/2,(q.y-d.y)/2,(q.t-d.t)/2⟩

private theorem half_eq (r d : V) : half (shift r 2 d) d = r := by
  simp [shift,half]

/-- Discard a proposed bit column if any difference is odd. -/
def search (ds : List V) : Nat → List V → V → Bool
  | 0, _, _ => false
  | fuel+1, seen, q =>
    if q = zero then true else
    if q ∈ seen then false else
    ds.any fun d =>
      let r := half q d
      decide (q = shift r 2 d) && search ds fuel (q::seen) r

private theorem sound {vs seen : List V} {q : V} {fuel : Nat}
    (yes : search (digits vs) fuel seen q) : Span vs q := by
  induction fuel generalizing seen q with
  | zero => contradiction
  | succ fuel ih =>
    rw [search] at yes
    split at yes
    · subst q; exact ⟨0,trivial_rep vs⟩
    split at yes
    · contradiction
    obtain ⟨d,hd,h⟩ := List.any_eq_true.mp yes
    obtain ⟨e,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    exact (of_decide_eq_true e).symm ▸ high hd (ih hr)

def size (v : V) := max v.x.natAbs (max v.y.natAbs v.t.natAbs)

def radius : List V → Nat
  | [] => 0
  | d::ds => max (size d) (radius ds)

private theorem small {ds : List V} {d : V} (h : d ∈ ds) : size d ≤ radius ds := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    rw [radius]
    rcases List.mem_cons.mp h with rfl|m
    · omega
    · have := ih m; omega

def interval (n : Nat) := (List.range (2*n+1)).map fun (i : Nat) => (i:Int)-n

theorem interval_mem {n : Nat} {x : Int} (h : x.natAbs ≤ n) : x ∈ interval n :=
  List.mem_map.mpr ⟨(x+n).toNat,List.mem_range.mpr (by omega),by omega⟩

private def cube (n : Nat) :=
  (interval n).flatMap fun x => (interval n).flatMap fun y =>
    (interval n).map fun t => V.mk x y t

private theorem cube_mem {q : V} {n : Nat} (h : size q ≤ n) : q ∈ cube n := by
  unfold size at h
  exact List.mem_flatMap.mpr ⟨q.x,interval_mem (by omega),List.mem_flatMap.mpr
    ⟨q.y,interval_mem (by omega),List.mem_map.mpr ⟨q.t,interval_mem (by omega),rfl⟩⟩⟩

private theorem times (xs : List Int) (f : Int → List V) (k : Nat)
    (h : ∀ i, (f i).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

private theorem cube_length (n : Nat) : (cube n).length = (2*n+1)^3 := by
  rw [cube,times _ _ ((2*n+1)*(2*n+1))]
  · simp [interval,Nat.pow_succ,Nat.mul_assoc]
  · intro x
    rw [times _ _ (2*n+1)]
    · simp [interval]
    · intro y; simp [interval]

private theorem minimal {vs : List V} {q : V} {b : Nat} (h : Rep b vs q) :
    ∃ a ≤ b, Rep a vs q ∧ ∀ c < a, ¬Rep c vs q := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases e : ∃ c < b, Rep c vs q
    · obtain ⟨c,lt,hc⟩ := e
      obtain ⟨a,le,ha⟩ := ih c lt hc
      exact ⟨a,by omega,ha⟩
    exact ⟨b,Nat.le_refl _,h,fun c lt hc => e ⟨c,lt,hc⟩⟩

private theorem shrink {x y : Int} {n : Nat} (a : (2*x+y).natAbs ≤ n)
    (b : y.natAbs ≤ n) : x.natAbs ≤ n := by omega

/-- Along a shortest representation the least possible maximum coefficient
strictly decreases. The pool of unused carries is needed only in the proof. -/
private theorem complete {vs : List V} {n : Nat} (bound : radius (digits vs) ≤ n)
    {fuel : Nat} (pool seen : List V) (len : pool.length ≤ fuel)
    (cover : ∀ v, size v ≤ n → v ∉ seen → v ∈ pool)
    {q : V} (sq : size q ≤ n) {b : Nat} (h : Rep b vs q)
    (fresh : ∀ v ∈ seen, ¬Rep b vs v) :
    search (digits vs) fuel seen q = true := by
  induction fuel generalizing pool seen q b with
  | zero =>
    have := List.length_pos_of_mem (cover q sq (fun m => fresh q m h))
    omega
  | succ fuel ih =>
    have new : q ∉ seen := fun m => fresh q m h
    have mem := cover q sq new
    have pos := List.length_pos_of_mem mem
    rw [search]
    split
    · rfl
    next nz =>
      obtain ⟨a,le,ha,least⟩ := minimal h
      have ap : a ≠ 0 := by rintro rfl; exact nz (empty_bits ha)
      obtain ⟨d,hd,r,hr,e⟩ := low ha
      have sr : size r ≤ n := by
        have sd := Nat.le_trans (small hd) bound
        rw [e] at sq
        simp only [size,shift,Nat.max_le] at sq sd ⊢
        exact ⟨shrink sq.1 sd.1,shrink sq.2.1 sd.2.1,shrink sq.2.2 sd.2.2⟩
      apply List.any_eq_true.mpr
      refine ⟨d,hd,?_⟩
      simp only [e,half_eq,decide_true,Bool.true_and]
      rw [← e]
      refine ih (pool.erase q) (q::seen) ?_ ?_ sr hr ?_
      · rw [List.length_erase_of_mem mem]; omega
      · intro v sv hv
        simp only [List.mem_cons,not_or] at hv
        exact (List.mem_erase_of_ne hv.1).mpr (cover _ sv hv.2)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|m
        · exact least _ (by omega)
        · exact fun bad => fresh v m (grow (by omega) bad)

def solve (vs : List V) (q : V) : Bool :=
  let ds := digits vs
  let n := max (size q) (radius ds)
  search ds ((2*n+1)^3) [] q

theorem solve_iff (vs : List V) (q : V) : solve vs q = true ↔ Span vs q := by
  refine ⟨fun h => sound h,?_⟩
  rintro ⟨b,h⟩
  let n := max (size q) (radius (digits vs))
  exact complete (Nat.le_max_right _ _) (cube n) [] (Nat.le_of_eq (cube_length n))
    (fun _ small _ => cube_mem small) (Nat.le_max_left _ _) h (by simp)

/-- The integer span of the listed generators, with no independence
or rank assumption. -/
def lattice : List V → V → Prop
  | [], q => q = zero
  | v::vs, q => ∃ (k : Int) (r : V), lattice vs r ∧ q = shift v k r

def signed : List V → List V
  | [] => []
  | v::vs => v :: ⟨-v.x,-v.y,-v.t⟩ :: signed vs

private theorem difference (v r : V) (a b : Nat) :
    shift v a (shift ⟨-v.x,-v.y,-v.t⟩ b r) = shift v ((a:Int)-b) r := by
  simp only [shift,Int.sub_mul,Int.mul_neg]
  congr 1 <;> omega

theorem signed_iff (vs : List V) (q : V) : Span (signed vs) q ↔ lattice vs q := by
  induction vs generalizing q with
  | nil => simp [Span,Rep,lattice,signed]
  | cons v vs ih =>
    simp only [signed,cons,lattice,ih]
    constructor
    · rintro ⟨a,_,⟨b,r,h,rfl⟩,rfl⟩
      exact ⟨_,r,h,difference ..⟩
    · rintro ⟨k,r,h,rfl⟩
      refine ⟨k.toNat,_,⟨(-k).toNat,r,h,rfl⟩,?_⟩
      rw [difference,show (k.toNat:Int)-(-k).toNat = k by omega]

structure Grid where
  base : V
  generators : List V

def Grid.atPoint (g : Grid) (x y : Int) (t : Nat) :=
  lattice g.generators ⟨x-g.base.x,y-g.base.y,(t:Int)-g.base.t⟩

/-- Intersect a grid with a product of two spatial rays and a time
progression. A zero stride on any axis means a singleton. -/
def Grid.meets (g : Grid) (x y dx dy : Int) (t p : Nat) :=
  solve (⟨-dx,0,0⟩ :: ⟨0,-dy,0⟩ :: ⟨0,0,-(p:Int)⟩ :: signed g.generators)
    ⟨x-g.base.x,y-g.base.y,(t:Int)-g.base.t⟩

theorem Grid.meets_iff (g : Grid) (x y dx dy : Int) (t p : Nat) :
    g.meets x y dx dy t p = true ↔ ∃ i j k : Nat,
      g.atPoint (x+i*dx) (y+j*dy) (t+k*p) := by
  simp only [meets,solve_iff,cons,signed_iff,atPoint,shift,V.mk.injEq,
    Int.natCast_add,Int.natCast_mul,Int.mul_neg,Int.mul_zero,Int.zero_add]
  constructor
  · rintro ⟨i,_,⟨j,_,⟨k,r,h,rfl⟩,rfl⟩,a,b,c⟩
    refine ⟨i,j,k,?_⟩
    refine Eq.mpr (congrArg (lattice g.generators) ?_) h
    cases r; dsimp at a b c
    congr 1 <;> omega
  · rintro ⟨i,j,k,h⟩
    exact ⟨i,_,⟨j,_,⟨k,_,h,rfl⟩,rfl⟩,by dsimp; omega,by dsimp; omega,by dsimp; omega⟩

end CA.GridCarry
