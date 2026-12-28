import Universal.Radius
/- A cross rule on q + q^4 + q^6 states simulates *every* radius-three target
   with a one-cell encoding in three steps. -/
namespace CA.RadiusThree

abbrev Point := Int × Int
def dir : Fin 5 → Point
  | 0 => (0,0) | 1 => (-1,0) | 2 => (1,0) | 3 => (0,-1) | 4 => (0,1)
def one : Fin 4 → Point
  | 0 => (-1,0) | 1 => (1,0) | 2 => (0,-1) | 3 => (0,1)
def two : Fin 6 → Point
  | 0 => (-2,0) | 1 => (2,0) | 2 => (0,-2) | 3 => (0,2) | 4 => (-1,0) | 5 => (1,0)
def plus (p q : Point) : Point := (p.1+q.1,p.2+q.2)
theorem cover2 : ∀ i, ∃ d j, plus (dir d) (one j) = two i := by decide +kernel
theorem cover3 (p : Point) (h : p.1.natAbs + p.2.natAbs ≤ 3) :
    ∃ d j, plus (dir d) (two j) = p := by
  have c : ∀ x y : Fin 7, let a : Int := x.val-3; let b : Int := y.val-3
    a.natAbs+b.natAbs ≤ 3 → ∃ d j, plus (dir d) (two j) = (a,b) := by decide +kernel
  have e := c ⟨(p.1+3).toNat,by omega⟩ ⟨(p.2+3).toNat,by omega⟩
  simp only [show ((p.1+3).toNat:Int)-3=p.1 by omega,
             show ((p.2+3).toNat:Int)-3=p.2 by omega] at e
  exact e h

variable {S : Type}
abbrev State (S : Type) := S ⊕ ((Fin 4 → S) ⊕ (Fin 6 → S))
def alphabet (a : Coded S) : Coded (State S) :=
  a.sum ((a.vector 4).sum (a.vector 6))
theorem size (a : Coded S) : (alphabet a).m = a.m + a.m^4 + a.m^6 := by
  simp [alphabet,Coded.sum,Coded.vector_size,Nat.add_assoc]
example : (alphabet (Coded.fin 2)).m = 82 := by decide

def take (o w e n s : State S) : Fin 5 → State S
  | 0 => o | 1 => w | 2 => e | 3 => n | 4 => s
theorem take_step (c : Config (State S)) (x y : Int) (i : Fin 5) :
    take (c x y) (c (x-1) y) (c (x+1) y) (c x (y-1)) (c x (y+1)) i =
      c (x+(dir i).1) (y+(dir i).2) := by
  have all : ∀ d : Fin 5, d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by decide
  rcases all i with rfl|rfl|rfl|rfl|rfl <;> simp [take,dir,Int.sub_eq_add_neg]

def get0 : State S → S
  | .inl a => a | .inr (.inl v) => v 0 | .inr (.inr v) => v 0
def get1 : State S → Fin 4 → S
  | .inr (.inl v) => v | q => fun _ => get0 q
def get2 : State S → Fin 6 → S
  | .inr (.inr v) => v | q => fun _ => get0 q

variable (B : Automaton S) (h : ∀ p ∈ B.nbhd, p.1.natAbs+p.2.natAbs ≤ 3)
def pick {n : Nat} (u : Fin n → Point) (p : Point) :
    Option (Fin 5 × Fin n) :=
  ((List.finRange 5).flatMap fun d => (List.finRange n).map fun j => (d,j)).find?
    (fun a => plus (dir a.1) (u a.2) == p)

theorem found {n : Nat} (u : Fin n → Point) (p : Point)
    (e : ∃ d j, plus (dir d) (u j) = p) : (pick u p).isSome = true := by
  cases h : pick u p with
  | some _ => rfl
  | none =>
    obtain ⟨d,j,eq⟩ := e
    unfold pick at h
    apply False.elim
    apply List.find?_eq_none.mp h (d,j)
    · exact List.mem_flatMap.mpr ⟨d,List.mem_finRange d,
        List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
    · exact beq_iff_eq.mpr eq

def route {n : Nat} (u : Fin n → Point) (p : Point)
    (e : ∃ d j, plus (dir d) (u j) = p) : Fin 5 × Fin n :=
  (pick u p).get (found u p e)

theorem route_ok {n : Nat} (u : Fin n → Point) (p : Point)
    (e : ∃ d j, plus (dir d) (u j) = p) :
    plus (dir (route u p e).1) (u (route u p e).2) = p := by
  have eq : pick u p = some (route u p e) := Option.get_mem (found u p e)
  unfold pick at eq
  have ok := List.find?_some eq
  exact beq_iff_eq.mp ok

include h in
def update (o w e n s : State S) : State S :=
  let t := take o w e n s
  match o with
  | .inl _ => .inr (.inl fun i => get0 (t i.succ))
  | .inr (.inl _) => .inr (.inr fun i =>
      let a := route one (two i) (cover2 i)
      get1 (t a.1) a.2)
  | .inr (.inr _) => .inl (B.rule fun i =>
      let a := route two (B.nbhd.get i) (cover3 _ (h _ (List.get_mem _ _)))
      get2 (t a.1) a.2)

theorem simulation :
    Runs (VN (update B h)).step B.step 1 3 := by
  refine ⟨fun a _ _ => .inl a,by decide,by decide,?_,?_⟩
  · intro a b e
    exact Sum.inl.inj (e 0 0 (by decide) (by decide) (by decide) (by decide))
  intro c
  let a : Config (State S) := fun x y => .inl (c x y)
  let b : Config (State S) := fun x y => .inr (.inl fun i => c (x+(one i).1) (y+(one i).2))
  let d : Config (State S) := fun x y => .inr (.inr fun i => c (x+(two i).1) (y+(two i).2))
  have step1 : (VN (update B h)).step a = b := by
    funext x y
    rw [VN_step]
    simp only [update,a,b]
    congr 2
    funext i
    have z : dir i.succ = one i := (show ∀ j : Fin 4, dir j.succ = one j by decide) i
    change get0 (take (a x y) (a (x-1) y) (a (x+1) y) (a x (y-1)) (a x (y+1)) i.succ) = _
    rw [take_step,z]
    rfl
  have step2 : (VN (update B h)).step b = d := by
    funext x y
    rw [VN_step]
    simp only [update,b,d]
    congr 2
    funext i
    let z := route one (two i) (cover2 i)
    have eq : plus (dir z.1) (one z.2) = two i := route_ok _ _ _
    change get1 (take (b x y) (b (x-1) y) (b (x+1) y) (b x (y-1)) (b x (y+1)) z.1) z.2 = _
    rw [take_step]
    simp only [b,get1,Int.add_assoc]
    rw [←eq]
    rfl
  have step3 : (VN (update B h)).step d = fun x y => Sum.inl (B.step c x y) := by
    funext x y
    rw [VN_step]
    simp only [update,d,Automaton.step]
    congr 2
    funext i
    let z := route two (B.nbhd.get i) (cover3 _ (h _ (List.get_mem _ _)))
    have eq : plus (dir z.1) (two z.2) = B.nbhd.get i := route_ok _ _ _
    change get2 (take (d x y) (d (x-1) y) (d (x+1) y) (d x (y-1)) (d x (y+1)) z.1) z.2 = _
    rw [take_step]
    simp only [d,get2,Int.add_assoc]
    rw [←eq]
    rfl
  unfold enc
  simp only [iter,Int.ediv_one]
  change (VN (update B h)).step ((VN (update B h)).step ((VN (update B h)).step a)) = _
  rw [step1,step2,step3]

#print axioms update
#print axioms simulation

theorem binary (A : Automaton (Fin 2))
    (small : ∀ p ∈ A.nbhd, p.1.natAbs + p.2.natAbs ≤ 3) :
    ∃ f : Fin 82 → Fin 82 → Fin 82 → Fin 82 → Fin 82 → Fin 82,
    Runs (VN f).step A.step 1 3 := by
  let a := alphabet (Coded.fin 2)
  let f := fun o w e n s => a.enc (update A small (a.dec o) (a.dec w) (a.dec e) (a.dec n) (a.dec s))
  have k : Runs (VN f).step (VN (update A small)).step 1 1 := by
    refine ⟨fun t _ _ => a.enc t, by decide, by decide, ?_, ?_⟩
    · intro t u e
      have eq : a.enc t = a.enc u := e 0 0 (by decide) (by decide) (by decide) (by decide)
      rw [←a.dec_enc t,eq,a.dec_enc]
    intro c
    funext x y
    simp only [iter, VN_step, enc, Int.ediv_one, f, a.dec_enc]
  exact ⟨f,k.trans (simulation A small)⟩

#print axioms binary
end CA.RadiusThree
