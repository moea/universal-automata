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

/- A head moves one square per step. In particular the two neighbours
   of a triggering cell cannot trigger at the same time. -/
private theorem off_parity (z : Instance) (n : Nat) (x : Int) (h : (x+n)%2 ≠ 0) :
    (iter step n (start z) x).2 = none := by
  induction n generalizing x with
  | zero => simp [iter, start, AlarmMachine.row, show x ≠ 0 by omega]
  | succ n ih =>
    rw [iter_add]
    simp only [iter, step, update, instruction, ih (x-1) (by omega), ih (x+1) (by omega)]
    rfl

private theorem first_row (z : Instance) (s : Nat) (x : Int)
    (hit : trigger (iter step s (start z) x) = true) (d : Int) (lo : -1 ≤ d) (hi : d ≤ 1) :
    target.step (initial (iter step s (start z))) (x+d) 1 =
      if d = 0 then fire else empty := by
  have parity : (x+s)%2 = 0 := by
    apply Classical.byContradiction
    intro ne
    simp [trigger, off_parity z s x ne] at hit
  by_cases h : d = 0
  · simp [target, VN_step, localStep, initial, seed, active, h, hit]
  · have quiet : trigger (iter step s (start z) (x+d)) = false := by
      simp [trigger, off_parity z s (x+d) (by omega)]
    simp [target, VN_step, localStep, initial, seed, active, quiet, h]
    rfl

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

theorem positive (hw : 0 < w) (φ : Symbol → Int → Int → β)
    {x i j : Int} (hi : 0 ≤ i) (hi' : i < w) (hj : 0 ≤ j) (hj' : j < w)
    (c : Int → Cell) (hit : trigger (c x) = true) (m : Nat) (hm : 0 < m) :
    let D := w * m
    ∀ p ∈ stamps D (φ fire i j) (φ empty i j),
      enc w φ (iter target.step (m+1) (initial c)) (w*x+i+p.1) (w+j+p.2.1) = p.2.2 := by
  let a := iter target.step (m+1) (initial c)
  have read := read_block (x := x) hw φ hi hi' hj hj' a
  obtain ⟨onRay, beyond⟩ := ray c x hit m
  change ∀ y : Int, 0 < y → y ≤ (m:Int)+1 → a x y = fire at onRay
  change ∀ i y : Int, (m:Int)+1 < y → a i y = empty at beyond
  change ∀ p ∈ stamps (w*m) _ _, enc w φ a _ _ = _
  simp only [stamps, List.forall_mem_cons,
    Int.add_zero]
  rw [show w+j+(w*m+w*m+w*m) = w*(1+(m:Int)+m+m)+j by simp [Int.mul_add]; omega,
      show w+j+(w*m+w*m) = w*(1+(m:Int)+m)+j by simp [Int.mul_add]; omega,
      show w+j+w*m = w*(1+(m:Int))+j by simp [Int.mul_add]; omega]
  exact ⟨by simpa using (read 1).trans (by rw [onRay 1 (by omega) (by omega)]),
    (read _).trans (by rw [onRay _ (by omega) (by omega)]),
    (read _).trans (by rw [beyond _ _ (by omega)]),
    (read _).trans (by rw [beyond _ _ (by omega)]), fun _ e => by cases e⟩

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
  refine ⟨w,D,i,j,g,ψ,φ fire i j,φ empty i j,hw,hd,hg,ne,⟨⟨m,rfl⟩,lo,hiD⟩,?_,?_,?_⟩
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
    refine ⟨iff_of_true halt ⟨s+1,x,?_⟩, iff_of_true halt ⟨g*(s+(m+1)),w*x+i,w+j,?_⟩⟩
    · intro p
      change iter F.step _ (enc w φ (initial c)) _ _ = _
      rw [sample, iter_add target.step, ordinary c s before, read]
      have e := first_row z s x hit ((p.val : Int)-1) (by omega) (by omega)
      simp only [iter, c, e]
      split <;> split <;> first | rfl | omega
    change ∀ p ∈ stamps D _ _, iter F.step _ (enc w φ (initial c)) _ _ = _
    rw [sample, iter_add target.step, ordinary c s before]
    exact positive hw φ hi hi' hj hj' _ hit m hm
  · have before (n : Nat) : ∀ s, s < n → ∀ x, trigger (iter step s c x) ≠ true :=
      fun s _ x e => halt ((stop z).mpr ⟨s,x,e⟩)
    refine ⟨iff_of_false halt ?_, iff_of_false halt ?_⟩
    · rintro ⟨k,x,observed⟩
      have center := observed 1
      change iter F.step (g*k) (enc w φ (initial c)) (w*(x+(1-1))+i) (w+j) = φ fire i j at center
      rw [Int.sub_self,Int.add_zero,sample,ordinary c k (before k),read] at center
      exact ne center.symm
    rintro ⟨t,X,Y,observed⟩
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

theorem four (h : IntrinsicallyUniversal F) : DetectsFour F := by
  obtain ⟨w,D,_,_,_,ψ,a,b,hw,hd,_,ne,_,per,finite,f⟩ := four_aligned h (vertical_radius F)
  exact ⟨w,D,ψ,a,b,hw,hd,ne,per,finite,fun z => (f z).2⟩

end CA.Weak.FourCells
