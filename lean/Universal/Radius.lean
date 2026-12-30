/- A cross can read any finite neighbourhood by routing one register
per offset. Section 5.4 uses this reduction for U, and Appendix B reuses it for V. -/
import Universal.Plane
namespace CA

/-- A symbolwise embedding has side one and retains its time cost. -/
theorem Runs.cellwise {S T : Type} {A : Config S → Config S} {B : Config T → Config T}
    (φ : T → S) (inj : ∀ s t, φ s = φ t → s = t) (G : Nat) (hG : 0 < G)
    (h : ∀ c : Config T, iter A G (fun x y => φ (c x y)) = fun x y => φ (B c x y)) :
    Runs A B 1 G := by
  refine ⟨fun t _ _ => φ t, by decide, hG,
    fun s t e => inj s t (e 0 0 (by decide) (by decide) (by decide) (by decide)), ?_⟩
  intro c
  unfold CA.enc
  simpa only [Int.ediv_one] using h c

theorem Sim.cellwise {S T : Type} {A : Config S → Config S} {B : Config T → Config T} (φ : T → S) (inj : ∀ s t, φ s = φ t → s = t) (G : Nat) (hG : 0 < G)
    (h : ∀ c : Config T, iter A G (fun x y => φ (c x y)) = fun x y => φ (B c x y)) : Sim A B := by
  exact ⟨1, G, Runs.cellwise φ inj G hG h⟩

/-- a set of states written as numbers below m -/
structure Coded (S : Type) where
  m : Nat
  enc : S → Fin m
  dec : Fin m → S
  dec_enc : ∀ s, dec (enc s) = s

/-- Transport a cross rule to a numbered alphabet with unit space and time costs. -/
def Coded.lift {S : Type} (a : Coded S) (f : S → S → S → S → S → S)
    (o w e u d : Fin a.m) := a.enc (f (a.dec o) (a.dec w) (a.dec e) (a.dec u) (a.dec d))

theorem Coded.runs {S : Type} (a : Coded S) (f : S → S → S → S → S → S) :
    Runs (VN (a.lift f)).step (VN f).step 1 1 := by
  apply Runs.cellwise a.enc (fun s t e => by rw [← a.dec_enc s,e,a.dec_enc]) 1 (by decide)
  intro c
  funext x y
  simp only [iter, VN_step, lift, a.dec_enc]

def Coded.fin (n : Nat) : Coded (Fin n) := ⟨n, id, id, fun _ => rfl⟩

def Coded.sum {S T : Type} (a : Coded S) (b : Coded T) : Coded (S ⊕ T) where
  m := a.m + b.m
  enc
    | .inl s => ⟨(a.enc s).val, by have := (a.enc s).isLt; omega⟩
    | .inr t => ⟨a.m + (b.enc t).val, by have := (b.enc t).isLt; omega⟩
  dec i := if h : i.val < a.m then .inl (a.dec ⟨i.val, h⟩) else .inr (b.dec ⟨i.val - a.m, by have := i.isLt; omega⟩)
  dec_enc s := by
    cases s with
    | inl s => simp [(a.enc s).isLt, a.dec_enc]
    | inr t => simp [b.dec_enc]

def Coded.prod {S T : Type} (a : Coded S) (b : Coded T) : Coded (S × T) where
  m := a.m * b.m
  enc s := ⟨(a.enc s.1).val + a.m * (b.enc s.2).val, by
    have h1 := (a.enc s.1).isLt
    have h2 := Nat.mul_le_mul_left a.m (show (b.enc s.2).val + 1 ≤ b.m from (b.enc s.2).isLt)
    rw [Nat.mul_add, Nat.mul_one] at h2; omega⟩
  dec i := (a.dec ⟨i.val % a.m, Nat.mod_lt _ (Nat.pos_of_lt_mul_right (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩, b.dec ⟨i.val / a.m, Nat.div_lt_of_lt_mul i.isLt⟩)
  dec_enc s := by
    have h1 := (a.enc s.1).isLt
    have e1 : ((a.enc s.1).val + a.m * (b.enc s.2).val) % a.m = (a.enc s.1).val := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have e2 : ((a.enc s.1).val + a.m * (b.enc s.2).val) / a.m = (b.enc s.2).val := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, Nat.zero_add]
    simp only [e1, e2, a.dec_enc, b.dec_enc]

/-- Number the vectors by adding one base-m digit at a time. -/
def Coded.vector {S : Type} (a : Coded S) : (n : Nat) → Coded (Fin n → S)
  | 0 => ⟨1, fun _ => 0, fun _ => Fin.elim0, fun f => funext fun i => Fin.elim0 i⟩
  | n+1 =>
    let b := (a.vector n).prod a
    ⟨b.m, fun f => b.enc (fun i => f i.succ, f 0),
     fun i => Fin.cases (b.dec i).2 (b.dec i).1,
     fun f => by
       simp only [b.dec_enc]
       funext i
       refine Fin.cases ?_ (fun j => ?_) i <;> rfl⟩

theorem Coded.vector_size {S : Type} (a : Coded S) (n : Nat) :
    (a.vector n).m = a.m ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vector, prod, ih, Nat.pow_succ]

/-! A clock and a register per offset are present only on the internal ticks. -/
namespace Route
variable {S : Type} (B : Automaton S) (k : Nat)

abbrev State := S ⊕ (Fin k × (Fin B.nbhd.length → S))

def alphabet (a : Coded S) : Coded (State B k) :=
  a.sum ((Coded.fin k).prod (a.vector B.nbhd.length))

theorem size (a : Coded S) :
    (alphabet B k a).m = a.m + k * a.m ^ B.nbhd.length := by
  simp only [alphabet, Coded.sum, Coded.prod, Coded.fin, Coded.vector_size]

/-- Move horizontally, then vertically, then wait. -/
def progress (x : Int) (t : Nat) : Int :=
  if (t : Int) < x then t else if x < -(t : Int) then -(t : Int) else x

def path (p : Int × Int) (t : Nat) :=
  (progress p.1 t, progress p.2 (t - p.1.natAbs))

theorem start (p : Int × Int) : path p 0 = (0,0) := by
  simp [path, progress]; omega

theorem finish (p : Int × Int) (t : Nat) (h : p.1.natAbs + p.2.natAbs ≤ t) :
    path p t = p := by
  apply Prod.ext <;> simp only [path,progress] <;> split <;> (try split) <;> omega

def takeStep {T : Type} (p : Int × Int) (t : Nat) (o w e n s : T) : T :=
  let a := path p t
  let b := path p (t+1)
  if b.1 < a.1 then w else if a.1 < b.1 then e
  else if b.2 < a.2 then n else if a.2 < b.2 then s else o

private theorem move (v : Int) (t : Nat) :
    let a := progress v t
    let b := progress v (t+1)
    a - 1 ≤ b ∧ b ≤ a + 1 ∧ (v.natAbs ≤ t → b = a) := by
  simp only [progress]; (repeat' split) <;> omega

theorem read_step {T : Type} (p : Int × Int) (t : Nat) (c : Config T) (x y : Int) :
    takeStep p t (c x y) (c (x-1) y) (c (x+1) y) (c x (y-1)) (c x (y+1)) =
      c (x + ((path p (t+1)).1 - (path p t).1))
        (y + ((path p (t+1)).2 - (path p t).2)) := by
  have hx := move p.1 t
  have hy := move p.2 (t-p.1.natAbs)
  simp only [takeStep,path]
  by_cases h : p.1.natAbs ≤ t
  · simp only [show t+1-p.1.natAbs = t-p.1.natAbs+1 by omega]
    (repeat' split) <;> congr 1 <;> omega
  · simp only [show t+1-p.1.natAbs = t-p.1.natAbs by omega]
    (repeat' split) <;> congr 1 <;> omega

def phase : State B k → Nat
  | .inl _ => 0
  | .inr (i,_) => i.val+1

def read : State B k → Fin B.nbhd.length → S
  | .inl z => fun _ => z
  | .inr (_,v) => v

def store (t : Nat) (v : Fin B.nbhd.length → S) : State B k :=
  if h : t < k then .inr (⟨t,h⟩,v) else .inl (B.rule v)

def update (o w e n s : State B k) : State B k :=
  let t := phase B k o
  store B k t fun i => read B k (takeStep (B.nbhd.get i) t o w e n s) i

def initial (c : Config S) : Config (State B k) := fun x y => .inl (c x y)

def running (c : Config S) (t : Nat) :=
  iter (VN (update B k)).step t (initial B k c)

/-- After t ticks, each register holds a symbol from the original configuration. -/
theorem gather (c : Config S) (t : Nat) (ht : t ≤ k) (x y : Int) :
    (VN (update B k)).step (running B k c t) x y =
      store B k t (fun i => let a := path (B.nbhd.get i) (t+1); c (x+a.1) (y+a.2)) := by
  induction t generalizing x y with
  | zero =>
    rw [VN_step]
    unfold update
    change store B k 0 _ = _
    congr 1
    funext i
    change read B k (takeStep _ 0 _ _ _ _ _) _ = _
    rw [read_step, start]
    simp [running, iter, initial, read]
  | succ t ih =>
    have prev (u v : Int) : running B k c (t+1) u v =
        Sum.inr (⟨t,ht⟩,fun i => let a := path (B.nbhd.get i) (t+1); c (u+a.1) (v+a.2)) := by
      unfold running
      rw [iter_add]
      change (VN _).step (running B k c t) u v = _
      rw [ih (by omega), store]
      split <;> first | rfl | omega
    rw [VN_step]
    unfold update
    rw [show phase B k (running B k c (t+1) x y) = t+1 by rw [prev]; rfl]
    apply congrArg (store B k (t+1))
    funext i
    rw [read_step,prev]
    simp only [read]
    congr 1 <;> omega

theorem runs (bound : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ k+1) :
    Runs (VN (update B k)).step B.step 1 (k+1) := by
  apply Runs.cellwise Sum.inl (fun _ _ e => Sum.inl.inj e) (k+1) (by omega)
  intro c
  rw [iter_add]
  funext x y
  change (VN _).step (running B k c k) x y = _
  rw [gather B k c k (by omega),store]
  split
  · omega
  simp only [Automaton.step, finish _ (k+1) (bound _ (List.get_mem _ _))]

theorem sim (bound : ∀ p ∈ B.nbhd, p.1.natAbs + p.2.natAbs ≤ k+1) :
    Sim (VN (update B k)).step B.step := (runs B k bound).sim

def radius : List (Int × Int) → Nat
  | [] => 1
  | p :: ps => max (p.1.natAbs + p.2.natAbs) (radius ps)

theorem radius_pos (l : List (Int × Int)) : 0 < radius l := by
  induction l <;> simp only [radius] <;> omega

theorem radius_bound (l : List (Int × Int)) :
    ∀ p ∈ l, p.1.natAbs + p.2.natAbs ≤ radius l - 1 + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro p h
    rw [radius]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih p h; omega

end Route

/-- It suffices to simulate the cross rules on all nonempty finite alphabets. -/
theorem universal_of_vn {T : Type} {A : Automaton T}
    (vn : ∀ {m : Nat}, 0 < m → ∀ f : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m,
      Simulates A (VN f)) : IntrinsicallyUniversal A := by
  intro n B
  let k := Route.radius B.nbhd - 1
  let a := Route.alphabet B k (Coded.fin n)
  by_cases h : n = 0
  · have no (s : Fin n) : False := by have := s.isLt; omega
    exact ⟨1,1,fun s => (no s).elim,by decide,by decide,fun s => (no s).elim,
      fun c => (no (c 0 0)).elim⟩
  have pos : 0 < a.m := by simp only [a, Route.size, Coded.fin]; omega
  let f := Route.update B k
  exact Sim.trans (vn pos (a.lift f))
    (Sim.trans (a.runs f).sim (Route.sim B k (Route.radius_bound B.nbhd)))

theorem street_universal : IntrinsicallyUniversal (Street Full.out) :=
  universal_of_vn street_simulates_vn

#print axioms street_universal
end CA
