import AlarmMachine
import IntrinsicAlarm

/- Aligned and unrestricted observers for any intrinsically universal host.
   The existing interpreter supplies the initial tape.
   Only the initial row is used. At a halt, a single extra state grows
   vertically. Two alarm pixels followed by two blank pixels distinguish
   the resulting column from any translate of any nonhalting orbit.
   At the first alarm the adjacent columns are still blank. -/
namespace CA.Weak.FourCells
open Alarm AlarmMachine

abbrev Symbol := Cell ⊕ Fin 1
def fire : Symbol := .inr 0
def empty : Symbol := .inl blank
def active : Symbol → Bool
  | .inl c => trigger c
  | .inr _ => true

def localStep (o w e u _d : Symbol) : Symbol :=
  if active u || active o then fire else
  match o, w, e with
  | .inl a, .inl b, .inl c => .inl (update a b c)
  | _, _, _ => empty

abbrev target := VN localStep
def initial (a : Int → Cell) : Config Symbol := fun x y => .inl (seed blank a x y)

theorem ordinary (a : Int → Cell) (n : Nat)
    (before : ∀ s, s < n → ∀ x, trigger (iter step s a x) ≠ true) :
    iter target.step n (initial a) = initial (iter step n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_add,iter_add step, ih (fun s hs => before s (by omega))]
    funext x y
    have h (i : Int) : trigger (seed blank (iter step n a) x i) = false := by
      by_cases hi : i = 0
      · simpa [seed,hi] using before n (by omega) x
      · simp only [seed, if_neg hi]; rfl
    simp only [iter, target, VN_step, initial, localStep, active, h, Bool.false_or, Bool.false_eq_true,
      if_false]
    simp only [seed, step]
    split <;> rfl

theorem ray (a : Int → Cell) (x : Int) (hit : trigger (a x) = true) (n : Nat) :
    let c := iter target.step (n+1) (initial a)
    (∀ y : Int, 0 < y → y ≤ (n:Int)+1 → c x y = fire) ∧
    (∀ i y : Int, (n:Int)+1 < y → c i y = empty) := by
  induction n with
  | zero =>
    constructor
    · intro y hy he
      rw [show y = 1 by omega]
      simp [iter, target, VN_step, localStep, initial, seed, active, hit]
    · intro i y hy
      simp only [iter, target, VN_step, initial, seed, if_neg (show y ≠ 0 by omega),
        if_neg (show y-1 ≠ 0 by omega), if_neg (show y+1 ≠ 0 by omega)]
      rfl
  | succ n ih =>
    obtain ⟨onRay, beyond⟩ := ih
    dsimp only
    rw [iter_add _ (n+1) 1]
    let a₁ := iter target.step (n+1) (initial a)
    change (∀ y : Int, 0 < y → y ≤ (↑(n+1 : Nat):Int)+1 → target.step a₁ x y = fire) ∧
      (∀ i y : Int, (↑(n+1 : Nat):Int)+1 < y → target.step a₁ i y = empty)
    change ∀ y : Int, 0 < y → y ≤ (n:Int)+1 → a₁ x y = fire at onRay
    change ∀ i y : Int, (n:Int)+1 < y → a₁ i y = empty at beyond
    constructor
    · intro y h hy
      rw [target, VN_step]
      by_cases le : y ≤ (n:Int)+1
      · rw [onRay y h le]
        simp [localStep, active, fire]
      · rw [onRay (y-1) (by omega) (by omega)]
        simp [localStep, active, fire]
    · intro i y hy
      simp (disch := omega) only [target, VN_step, beyond]
      rfl

/-- At a halt no further instructions are available. Only the head
column can burn, and the other columns remain blank above the tape. -/
private def stopped (x i y : Int) (v : Symbol) : Prop :=
  (v = fire ∧ i = x) ∨ ∃ b, v = .inl b ∧ instruction b = none ∧
    (i ≠ x → b.2 = none) ∧ (0 < y → b = blank)

private theorem spark {x i y : Int} {v : Symbol} (h : stopped x i y v)
    (on : active v = true) : i = x := by
  rcases h with ⟨_,e⟩ | ⟨b,rfl,_,away,_⟩
  · exact e
  by_cases e : i = x
  · exact e
  simp [active,trigger,away e] at on

private theorem stable {x : Int} {c : Config Symbol} (h : ∀ i y, stopped x i y (c i y))
    (i y : Int) : stopped x i y (target.step c i y) := by
  rw [target,VN_step]
  unfold localStep
  split
  · rename_i live
    refine .inl ⟨rfl,?_⟩
    rcases Bool.or_eq_true_iff.mp live with a|a
    · exact spark (h _ _) a
    · exact spark (h _ _) a
  have quiet : stopped x i y empty := .inr ⟨blank,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  rcases h i y with ⟨o,_⟩ | ⟨a,o,oa,_,ha⟩
  · rw [o]; exact quiet
  rcases h (i-1) y with ⟨w,_⟩ | ⟨b,w,wb,_⟩
  · rw [o,w]; exact quiet
  rcases h (i+1) y with ⟨e,_⟩ | ⟨d,e,ed,_⟩
  · rw [o,w,e]; exact quiet
  rw [o,w,e]
  simp only [update,oa,wb,ed]
  exact .inr ⟨(a.1,none),rfl,rfl,fun _ => rfl,fun hy => by rw [ha hy]; rfl⟩

def column (m : Nat) : Config Symbol := fun i y =>
  if i = 0 ∧ y ≤ (m:Int)+1 then fire else empty

theorem picture (z : Instance) (s : Nat) (x : Int)
    (hit : trigger (iter step s (start z) x) = true) (m : Nat) (i y : Int) (hy : 0 < y) :
    iter target.step (m+1) (initial (iter step s (start z))) (x+i) y = column m i y := by
  let a := iter step s (start z)
  have invariant (k : Nat) : ∀ u v, stopped x u v (iter target.step k (initial a) u v) := by
    induction k with
    | zero =>
      intro u v
      simp only [iter,initial,seed]
      split
      · have p := stopped_row z s x hit u
        exact .inr ⟨a u,rfl,p.1,p.2,by omega⟩
      exact .inr ⟨blank,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
    | succ k ih =>
      rw [iter_add]
      exact stable ih
  obtain ⟨lit,above⟩ := ray a x hit m
  unfold column
  split
  · rename_i test
    rw [test.1,Int.add_zero]
    exact lit _ hy test.2
  rename_i no
  by_cases far : (m:Int)+1 < y
  · exact above _ _ far
  rcases invariant (m+1) (x+i) y with ⟨_,e⟩ | ⟨b,eq,_,_,hb⟩
  · omega
  exact eq.trans (congrArg Sum.inl (hb hy))

variable {β : Type} {F : Automaton β} {w : Int} {g R : Nat}
variable {φ : Symbol → Int → Int → β}

private theorem rounds
    (sim : ∀ c, iter F.step g (enc w φ c) = enc w φ (target.step c))
    (a : Config Symbol) (n : Nat) :
    iter F.step (g*n) (enc w φ a) = enc w φ (iter target.step n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, iter_add, ih, sim, iter_add target.step]
    rfl

/-- Only the vertical component of each neighbourhood offset matters. -/
def VerticalBound (F : Automaton β) (R : Nat) : Prop :=
  ∀ p ∈ F.nbhd, p.2.natAbs ≤ R

theorem vertical_radius (F : Automaton β) : VerticalBound F (Route.radius F.nbhd) :=
  fun p hp => (radius_bound F p hp).2

/-- Between resets the disturbed strip grows by at most R rows per tick
    on either side. Outside it, vertical residues determine every column. -/
theorem outside (bound : VerticalBound F R) (hw : 0 < w) (a : Int → Cell)
    (φ : Symbol → Int → Int → β) (u : Nat) (x y z : Int)
    (hy : y < -↑(R*u) ∨ w + ↑(R*u) ≤ y) (hz : z < -↑(R*u) ∨ w + ↑(R*u) ≤ z)
    (same : y % w = z % w) :
    iter F.step u (enc w φ (initial a)) x y =
    iter F.step u (enc w φ (initial a)) x z := by
  induction u generalizing x y z with
  | zero =>
    have off (i : Int) (hi : i < 0 ∨ w ≤ i) : i / w ≠ 0 := by
      have := Int.emod_add_mul_ediv i w
      have := Int.emod_nonneg i (by omega : w ≠ 0)
      have := Int.emod_lt_of_pos i hw
      intro e
      simp only [e,Int.mul_zero] at *
      omega
    simp only [iter,enc,initial,seed,if_neg (off y (by omega)),if_neg (off z (by omega)),same]
  | succ u ih =>
    rw [iter_add]
    rw [Nat.mul_succ] at hy hz
    apply congrArg F.rule
    funext k
    have h := bound _ (List.get_mem F.nbhd k)
    apply ih
    · omega
    · omega
    · rw [← Int.emod_add_emod y, same, Int.emod_add_emod]

def stamps (D : Int) (a b : β) : List (Int × Int × β) :=
  [(0,0,a),(0,D,a),(0,D+D,b),(0,D+D+D,b)]

theorem stamps_distinct {D : Int} (hd : 0 < D) (a b : β) :
    ((stamps D a b).map fun p => (p.1, p.2.1)).Nodup := by
  simp [stamps]
  omega

theorem exclude (bound : VerticalBound F R) (hw : 0 < w)
    (φ : Symbol → Int → Int → β) (c : Int → Cell) (u : Nat)
    {D : Int} (hd : w + 2*↑(R*u) ≤ D) (dvd : w ∣ D)
    {a b : β} (ne : a ≠ b) (X Y : Int)
    (m : ∀ p ∈ stamps D a b, iter F.step u (enc w φ (initial c)) (X+p.1) (Y+p.2.1) = p.2.2) :
    False := by
  let H := iter F.step u (enc w φ (initial c)) X
  have h : H Y = a ∧ H (Y+D) = a ∧ H (Y+(D+D)) = b ∧ H (Y+(D+D+D)) = b := by
    simpa [H, stamps] using m
  let ok := fun i : Int => i < -↑(R*u) ∨ w + ↑(R*u) ≤ i
  have pair (i j : Int) (gap : D ≤ j-i) (v : β) (p : H i = v) (q : H j = v)
      (e : i % w = Y % w) (f : j % w = Y % w) :
      ∃ k, ok k ∧ H k = v ∧ k % w = Y % w := by
    by_cases r : ok i
    · exact ⟨i,r,p,e⟩
    · exact ⟨j,by unfold ok at *; omega,q,f⟩
  have rem (x : Int) : (x+D)%w = x%w := by
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd dvd, Int.add_zero, Int.emod_emod]
  obtain ⟨i,hi,h₁,e₁⟩ := pair _ _ (by omega) a h.1 h.2.1 rfl (rem _)
  obtain ⟨j,hj,h₂,e₂⟩ := pair _ _ (by omega) b h.2.2.1 h.2.2.2
    (by simp only [← Int.add_assoc,rem]) (by simp only [← Int.add_assoc,rem])
  exact ne (h₁.symm.trans ((outside bound hw c φ u X i j hi hj (e₁.trans e₂.symm)).trans h₂))

private theorem read_block (hw : 0 < w) (φ : Symbol → Int → Int → β)
    {x i j : Int} (hi : 0 ≤ i) (hi' : i < w) (hj : 0 ≤ j) (hj' : j < w)
    (a : Config Symbol) (k : Int) :
    enc w φ a (w*x+i) (w*k+j) = φ (a x k) i j := by
  simp only [enc, Int.mul_add_ediv_left _ _ (show w ≠ 0 by omega),
    Int.ediv_eq_zero_of_lt hi hi', Int.ediv_eq_zero_of_lt hj hj', Int.add_zero]
  rw [Int.add_comm (w*x), Int.add_comm (w*k), Int.add_mul_emod_self_left,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj']

private theorem read_stamps (hw : 0 < w) (φ : Symbol → Int → Int → β)
    {x i j : Int} (hi : 0 ≤ i) (hi' : i < w) (hj : 0 ≤ j) (hj' : j < w)
    (a : Config Symbol) (m : Nat) (hm : 0 < m)
    (onRay : ∀ y : Int, 0 < y → y ≤ (m:Int)+1 → a x y = fire)
    (beyond : ∀ i y : Int, (m:Int)+1 < y → a i y = empty) :
    ∀ p ∈ stamps (w*m) (φ fire i j) (φ empty i j),
      enc w φ a (w*x+i+p.1) (w+j+p.2.1) = p.2.2 := by
  have read := read_block (x := x) hw φ hi hi' hj hj' a
  simp only [stamps, List.forall_mem_cons,
    Int.add_zero]
  rw [show w+j+(w*m+w*m+w*m) = w*(1+(m:Int)+m+m)+j by simp [Int.mul_add]; omega,
      show w+j+(w*m+w*m) = w*(1+(m:Int)+m)+j by simp [Int.mul_add]; omega,
      show w+j+w*m = w*(1+(m:Int))+j by simp [Int.mul_add]; omega]
  exact ⟨by simpa using (read 1).trans (by rw [onRay 1 (by omega) (by omega)]),
    (read _).trans (by rw [onRay _ (by omega) (by omega)]),
    (read _).trans (by rw [beyond _ _ (by omega)]),
    (read _).trans (by rw [beyond _ _ (by omega)]), fun _ e => by cases e⟩

theorem positive (hw : 0 < w) (φ : Symbol → Int → Int → β)
    {x i j : Int} (hi : 0 ≤ i) (hi' : i < w) (hj : 0 ≤ j) (hj' : j < w)
    (c : Int → Cell) (hit : trigger (c x) = true) (m : Nat) (hm : 0 < m) :
    let D := w * m
    ∀ p ∈ stamps D (φ fire i j) (φ empty i j),
      enc w φ (iter target.step (m+1) (initial c)) (w*x+i+p.1) (w+j+p.2.1) = p.2.2 := by
  obtain ⟨onRay, beyond⟩ := ray c x hit m
  exact read_stamps hw φ hi hi' hj hj' _ m hm onRay beyond

/-- A fixed window starting one block to the left of the alarm pixel.
The column at offset w contains the four separating samples. -/
private def tile (w i j : Int) (φ : Symbol → Int → Int → β) (m : Nat) : Config β :=
  fun a b => enc w φ (column m) (i-w+a) (w+j+b)

private theorem tile_at (hw : 0 < w) (φ : Symbol → Int → Int → β)
    (i j : Int) (hj : 0 ≤ j) (z : Instance) (s : Nat) (x : Int)
    (hit : trigger (iter step s (start z) x) = true) (m : Nat) (a b : Int) (hb : 0 ≤ b) :
    enc w φ (iter target.step (m+1) (initial (iter step s (start z))))
      (w*x+i-w+a) (w+j+b) = tile w i j φ m a b := by
  have hy : 1 ≤ (w+j+b)/w := Int.le_ediv_of_mul_le hw (by rw [Int.one_mul]; omega)
  simp only [tile,enc,show w*x+i-w+a = w*x+(i-w+a) by omega,
    Int.mul_add_ediv_left _ _ (show w ≠ 0 by omega),picture z s x hit m _ _ hy]
  rw [Int.add_comm (w*x),Int.add_mul_emod_self_left]

private theorem tile_stamps (hw : 0 < w) (φ : Symbol → Int → Int → β)
    {i j : Int} (hi : 0 ≤ i) (hi' : i < w) (hj : 0 ≤ j) (hj' : j < w)
    (m : Nat) (hm : 0 < m) :
    ∀ p ∈ stamps (w*m) (φ fire i j) (φ empty i j), tile w i j φ m (w+p.1) p.2.1 = p.2.2 := by
  intro p hp
  unfold tile
  rw [show i-w+(w+p.1) = w*0+i+p.1 by omega]
  exact read_stamps hw φ hi hi' hj hj' (column m) m hm
    (fun y _ h => if_pos ⟨rfl,h⟩) (fun _ _ h => if_neg (fun e => by omega)) p hp

def DetectsFour (F : Automaton β) : Prop :=
  ∃ (w D : Int) (ψ : Cell → Int → Int → β) (a b : β),
    0 < w ∧ 0 < D ∧ a ≠ b ∧
    Periodic w (enc w ψ (fun _ _ => blank)) ∧
    (∀ z, Outside (enc w ψ (seed blank (start z))) (enc w ψ (fun _ _ => blank))) ∧
    ∀ z, z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ stamps D a b,
      iter F.step t (enc w ψ (seed blank (start z))) (X+p.1) (Y+p.2.1) = p.2.2

/-- At simulation times look in simulated row one for a fire
    pixel flanked by two copies of the corresponding blank pixel. -/
def Aligned (F : Automaton β) (w i j : Int) (g : Nat) (a b : β) (c : Config β) : Prop :=
  ∃ (k : Nat) (x : Int), ∀ p : Fin 3,
    iter F.step (g*k) c (w*(x+((p.val : Int)-1))+i) (w+j) = if p.val = 1 then a else b

/-- Maximum height of the disturbed strip strictly before the next reset. -/
def height (w : Int) (R g : Nat) : Int := w + 2*↑(R*(g-1))

/-- Round the height up to the first multiple of the block side.
The interval of possible spacings has exactly one such multiple. -/
private theorem spacing (hw : 0 < w) (R g : Nat) :
    ∃ m : Nat, 0 < m ∧ height w R g ≤ w*m ∧ w*m ≤ height w R g + w - 1 := by
  let z := height w R g + w - 1
  have h : w ≤ height w R g := by unfold height; omega
  have rem := Int.emod_nonneg z (show w ≠ 0 by omega)
  have lt := Int.emod_lt_of_pos z hw
  have div := Int.emod_add_mul_ediv z w
  have pos : 0 < z/w := by
    apply Int.le_ediv_of_mul_le hw (a := 1)
    rw [Int.one_mul]
    unfold z
    omega
  refine ⟨(z/w).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (Int.le_of_lt pos)]
  unfold z at *
  omega

/-- All readings are on one configuration. Only the first two tests use
the block grid. The single pixel reads the centre of the aligned triple. -/
structure Readings (F : Automaton β) (w D i j : Int) (g : Nat) (a b : β)
    (H c : Config β) (z : Instance) : Prop where
  centre : z.halts ↔ ∃ (k : Nat) (x : Int), iter F.step (g*k) c (w*x+i) (w+j) = a
  aligned : z.halts ↔ Aligned F w i j g a b c
  sparse : z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ stamps D a b,
    iter F.step t c (X+p.1) (Y+p.2.1) = p.2.2
  square : z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ u v : Int,
    0 ≤ u → u < 3*D+1 → 0 ≤ v → v < 3*D+1 → iter F.step t c (X+u) (Y+v) = H u v

/-- A fixed encoder, exterior and observers for every input to the interpreter. -/
structure AlarmWitness (F : Automaton β) (R : Nat) where
  side : Int
  gap : Int
  i : Int
  j : Int
  delay : Nat
  code : Cell → Int → Int → β
  alarm : β
  background : β
  tile : Config β
  side_pos : 0 < side
  gap_pos : 0 < gap
  delay_pos : 0 < delay
  distinguishes : alarm ≠ background
  spacing : side ∣ gap ∧ height side R delay ≤ gap ∧ gap ≤ height side R delay + side - 1
  periodic : Periodic side (enc side code (fun _ _ => blank))
  finite : ∀ z, Outside (enc side code (seed blank (start z))) (enc side code (fun _ _ => blank))
  detects : ∀ z, Readings F side gap i j delay alarm background tile
    (enc side code (seed blank (start z))) z

theorem alarm_witness (h : IntrinsicallyUniversal F) (bound : VerticalBound F R) :
    Nonempty (AlarmWitness F R) := by
  obtain ⟨w,g,φ,hw,hg,inj,sim⟩ :=
    Sim.trans (h _ _) (((coded.sum (Coded.fin 1)).runs localStep).sim)
  have diff : ∃ i j : Int, 0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < w ∧ φ fire i j ≠ φ empty i j := by
    apply Classical.byContradiction
    intro bad
    have e : fire = empty := inj _ _ (fun i j l r t b => Classical.byContradiction
      (fun ne => bad ⟨i,j,l,r,t,b,ne⟩))
    contradiction
  obtain ⟨i,j,hi,hi',hj,hj',ne⟩ := diff
  obtain ⟨m,hm,lo,hiD⟩ := spacing hw R g
  let D : Int := w*m
  have hd := Int.mul_pos hw (show 0 < (m:Int) by omega)
  let ψ : Cell → Int → Int → β := fun c => φ (.inl c)
  refine ⟨⟨w,D,i,j,g,ψ,φ fire i j,φ empty i j,tile w i j φ m,
    hw,hd,hg,ne,⟨⟨m,rfl⟩,lo,hiD⟩,?_,?_,?_⟩⟩
  · intro x y u v hx hy
    simp only [enc,hx,hy]
  · intro z
    obtain ⟨n,s⟩ := support z
    let N := ((n:Int)+1)*w
    have he : N = n*w+w := by simp [N,Int.add_mul]
    have zero (a : Int) : a/w = 0 → 0 ≤ a ∧ a < w := by
      intro e
      have := Int.emod_add_mul_ediv a w
      have := Int.emod_nonneg a (show w ≠ 0 by omega)
      have := Int.emod_lt_of_pos a hw
      simp only [e, Int.mul_zero] at *
      omega
    refine ⟨N.toNat, ?_⟩
    intro x y hy
    have aux : w ≤ N := by
      have := Int.mul_nonneg (show 0 ≤ (n:Int) by omega) (show 0 ≤ w by omega)
      omega
    have blankAt : seed blank (start z) (x/w) (y/w) = blank := by
      unfold seed
      split
      next h =>
        have := zero y h
        apply s
        rcases hy with hy|hy|hy|hy
        · left
          apply Int.ediv_lt_of_lt_mul hw
          rw [Int.neg_mul]
          omega
        · have := Int.le_ediv_of_mul_le hw (a := (n:Int)+1) (b := x) (by change N ≤ x; omega)
          omega
        · omega
        · omega
      · rfl
    simp only [enc,blankAt]
  intro z
  let c := start z
  have sample := rounds sim (initial c)
  have read (a : Config Symbol) (x : Int) :
      enc w φ a (w*x+i) (w+j) = φ (a x 1) i j := by
    simpa only [Int.mul_one] using read_block (x := x) hw φ hi hi' hj hj' a 1
  by_cases halt : z.halts
  · obtain ⟨s,x,hit⟩ := (stop z).mp halt
    have before : ∀ t, t < s → ∀ y, trigger (iter step t c y) ≠ true := by
      intro t lt y h
      have e := once z t y h (s-t-1) x
      rw [show t+(s-t-1)+1=s by omega,hit] at e
      contradiction
    refine ⟨iff_of_true halt ⟨s+1,x,?_⟩, iff_of_true halt ⟨s+1,x,?_⟩,
      iff_of_true halt ⟨g*(s+(m+1)),w*x+i,w+j,?_⟩,
      iff_of_true halt ⟨g*(s+(m+1)),w*x+i-w,w+j,?_⟩⟩
    · change iter F.step _ (enc w φ (initial c)) _ _ = _
      rw [sample, iter_add target.step, ordinary c s before, read]
      have e := picture z s x hit 0 0 1 (by decide)
      simp only [iter,c,column,Int.add_zero] at e ⊢
      rw [e]
      rfl
    · intro p
      change iter F.step _ (enc w φ (initial c)) _ _ = _
      rw [sample, iter_add target.step, ordinary c s before, read]
      have e := picture z s x hit 0 ((p.val : Int)-1) 1 (by decide)
      simp only [iter,c,column] at e ⊢
      rw [e]
      split <;> split <;> first | rfl | omega
    · change ∀ p ∈ stamps D _ _, iter F.step _ (enc w φ (initial c)) _ _ = _
      rw [sample, iter_add target.step, ordinary c s before]
      exact positive hw φ hi hi' hj hj' _ hit m hm
    · intro a b _ _ hb _
      change iter F.step _ (enc w φ (initial c)) _ _ = _
      rw [sample, iter_add target.step, ordinary c s before]
      exact tile_at hw φ i j hj z s x hit m a b hb
  · have before (n : Nat) : ∀ s, s < n → ∀ x, trigger (iter step s c x) ≠ true :=
      fun s _ x e => halt ((stop z).mpr ⟨s,x,e⟩)
    have noStamps (t : Nat) (X Y : Int) (observed : ∀ p ∈ stamps D (φ fire i j) (φ empty i j),
        iter F.step t (enc w φ (initial c)) (X+p.1) (Y+p.2.1) = p.2.2) : False := by
      let u := t%g
      have hu : u < g := Nat.mod_lt _ hg
      have hdu : w + 2*↑(R*u) ≤ D := by
        have := Nat.mul_le_mul_left R (show u ≤ g-1 by omega)
        unfold height at lo
        unfold D
        omega
      apply exclude bound hw φ (iter step (t/g) c) u hdu ⟨m,rfl⟩ ne X Y
      rw [← ordinary c (t/g) (before _), ← sample, ← iter_add, Nat.div_add_mod]
      exact observed
    have noCentre (k : Nat) (x : Int) :
        iter F.step (g*k) (enc w φ (initial c)) (w*x+i) (w+j) ≠ φ fire i j := by
      rw [sample,ordinary c k (before k),read]
      exact Ne.symm ne
    refine ⟨iff_of_false halt ?_, iff_of_false halt ?_, iff_of_false halt ?_, iff_of_false halt ?_⟩
    · rintro ⟨k,x,hit⟩
      exact noCentre k x hit
    · rintro ⟨k,x,observed⟩
      apply noCentre k x
      simpa using observed 1
    · rintro ⟨t,X,Y,obs⟩
      exact noStamps t X Y obs
    · rintro ⟨t,X,Y,obs⟩
      apply noStamps t (X+w) Y
      intro p hp
      have dw : w ≤ D := by unfold height at lo; unfold D; omega
      have b : 0 ≤ w+p.1 ∧ w+p.1 < 3*D+1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < 3*D+1 := by
        simp only [stamps,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl <;> dsimp <;> omega
      rw [Int.add_assoc]
      exact (obs _ _ b.1 b.2.1 b.2.2.1 b.2.2.2).trans (tile_stamps hw φ hi hi' hj hj' m hm p hp)

/-- All three observers use exactly the same encoded configuration. The
unrestricted test has span 3D+1 with D the least multiple of w covering
the disturbed strip. The filled square has the same side as this span. The bound also includes one-tick simulations. -/
theorem four_filled (h : IntrinsicallyUniversal F) (bound : VerticalBound F R) :
    ∃ (w D i j : Int) (g : Nat) (ψ : Cell → Int → Int → β) (a b : β) (H : Config β),
      0 < w ∧ 0 < D ∧ 0 < g ∧ a ≠ b ∧
      (w ∣ D ∧ height w R g ≤ D ∧ D ≤ height w R g + w - 1) ∧
      Periodic w (enc w ψ (fun _ _ => blank)) ∧
      (∀ z, Outside (enc w ψ (seed blank (start z))) (enc w ψ (fun _ _ => blank))) ∧
      ∀ z, let c := enc w ψ (seed blank (start z))
           (z.halts ↔ Aligned F w i j g a b c) ∧
           (z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ stamps D a b,
             iter F.step t c (X+p.1) (Y+p.2.1) = p.2.2) ∧
           (z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ a b : Int,
             0 ≤ a → a < 3*D+1 → 0 ≤ b → b < 3*D+1 →
             iter F.step t c (X+a) (Y+b) = H a b) := by
  obtain ⟨d⟩ := alarm_witness h bound
  exact ⟨d.side,d.gap,d.i,d.j,d.delay,d.code,d.alarm,d.background,d.tile,
    d.side_pos,d.gap_pos,d.delay_pos,d.distinguishes,d.spacing,d.periodic,d.finite,
    fun z => ⟨(d.detects z).aligned,(d.detects z).sparse,(d.detects z).square⟩⟩

/-- Both observers use exactly the same encoded configuration. The
unrestricted test has span 3D+1 with D the least multiple of w covering
the disturbed strip. The bound also includes one-tick simulations. -/
theorem four_aligned (h : IntrinsicallyUniversal F) (bound : VerticalBound F R) :
    ∃ (w D i j : Int) (g : Nat) (ψ : Cell → Int → Int → β) (a b : β),
      0 < w ∧ 0 < D ∧ 0 < g ∧ a ≠ b ∧
      (w ∣ D ∧ height w R g ≤ D ∧ D ≤ height w R g + w - 1) ∧
      Periodic w (enc w ψ (fun _ _ => blank)) ∧
      (∀ z, Outside (enc w ψ (seed blank (start z))) (enc w ψ (fun _ _ => blank))) ∧
      ∀ z, let c := enc w ψ (seed blank (start z))
           (z.halts ↔ Aligned F w i j g a b c) ∧
           (z.halts ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ stamps D a b,
             iter F.step t c (X+p.1) (Y+p.2.1) = p.2.2) := by
  obtain ⟨w,D,i,j,g,ψ,a,b,_,hw,hd,hg,ne,d,per,out,v⟩ := four_filled h bound
  exact ⟨w,D,i,j,g,ψ,a,b,hw,hd,hg,ne,d,per,out,fun z => ⟨(v z).1,(v z).2.1⟩⟩

theorem four (h : IntrinsicallyUniversal F) : DetectsFour F := by
  obtain ⟨w,D,_,_,_,ψ,a,b,hw,hd,_,ne,_,per,finite,f⟩ := four_aligned h (vertical_radius F)
  exact ⟨w,D,ψ,a,b,hw,hd,ne,per,finite,fun z => (f z).2⟩

end CA.Weak.FourCells
