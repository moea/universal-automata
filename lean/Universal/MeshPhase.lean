import Universal.MeshProgram

/-! The phases of the program as transformations of the array of records, and the program of
the complete sort. -/
namespace CA.Mesh

/-! ### Properties of records under the array operations -/
section arrays
variable {α : Type} (key : α → Nat) {Q : α → Prop} {R W : Nat}

def Each (Q : α → Prop) (R W : Nat) (M : Arr α) : Prop := ∀ r x, r < R → x < W → Q (M r x)
def Some (Q : α → Prop) (R W : Nat) (M : Arr α) : Prop := ∃ r x, r < R ∧ x < W ∧ Q (M r x)

theorem hsort_each (even : W % 2 = 0) (sn : Bool) {M : Arr α} (h : Each Q R W M) : Each Q R W (hsort key W sn M) := by
  intro r x hr hx
  rw [hsort, hrounds_line key even sn M _ r x hx]
  exact rounds_all key (fun p hp => h r _ hr (pos_lt hp)) _ _ (pos_lt hx)

theorem vsort_each {M : Arr α} (h : Each Q R W M) : Each Q R W (vsort key R M) := by
  intro r x hr hx
  rw [vsort, vrounds_line]
  exact rounds_all key (fun p hp => h p x hp hx) _ _ hr

theorem hsort_some (even : W % 2 = 0) (sn : Bool) {M : Arr α} (h : Some Q R W M) : Some Q R W (hsort key W sn M) := by
  obtain ⟨r, x, hr, hx, q⟩ := h
  obtain ⟨p, hp, q⟩ := rounds_some key (L := W) (a := fun p => M r (pos W sn r p)) (Q := Q)
    ⟨pos W sn r x, pos_lt hx, by show Q (M r _); rw [pos_pos hx]; exact q⟩ (W + 2)
  refine ⟨r, pos W sn r p, hr, pos_lt hp, ?_⟩
  rw [hsort, hrounds_line key even sn M _ r _ (pos_lt hp), pos_pos hp]
  exact q

theorem vsort_some {M : Arr α} (h : Some Q R W M) : Some Q R W (vsort key R M) := by
  obtain ⟨r, x, hr, hx, q⟩ := h
  obtain ⟨p, hp, q⟩ := rounds_some key (L := R) (a := fun i => M i x) (Q := Q) ⟨r, hr, q⟩ (R + 2)
  exact ⟨p, x, hp, hx, by rw [vsort, vrounds_line]; exact q⟩
end arrays

/-! ### The permutations and their inverses -/

theorem split_join {s : Nat} (q : Nat) {m : Nat} (hm : m < s) : (q * s + m) / s = q ∧ (q * s + m) % s = m := by
  have hs : 0 < s := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  exact ⟨rfl, rfl⟩

theorem join_split (s x : Nat) : x / s * s + x % s = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x s

theorem add_rot {s a b : Nat} (ha : a < s) (hb : b < s) :
    ((a + b) % s + s - b) % s = a ∧ ((a + s - b) % s + b) % s = a := by
  constructor
  · by_cases h : a + b < s
    · rw [Nat.mod_eq_of_lt h, show a + b + s - b = a + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have e : (a + b) % s = a + b - s := by
        rw [show a + b = (a + b - s) + s by omega, Nat.add_mod_right, Nat.add_sub_cancel]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e, show a + b - s + s - b = a by omega, Nat.mod_eq_of_lt ha]
  · rw [rot_eq ha hb]
    split
    · rw [show a - b + b = a by omega, Nat.mod_eq_of_lt ha]
    · rw [show a + s - b + b = a + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

section inverse
variable {s : Nat} (hs : 0 < s)
include hs

theorem d1_lt {r x : Nat} (hx : x < s * s) : d1 s r x < s * s :=
  join_lt (Nat.div_lt_of_lt_mul hx) (Nat.mod_lt _ hs)
theorem d2_lt {r x : Nat} : d2 s r x < s * s := join_lt (Nat.mod_lt _ hs) (Nat.mod_lt _ hs)
theorem d3_lt {ρ r x : Nat} (hr : r < ρ * s) : d3 s r x < ρ * s :=
  join_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)) (Nat.mod_lt _ hs)

theorem id1 (r x : Nat) : i1 s r (d1 s r x) = x ∧ d1 s r (i1 s r x) = x := by
  have a := Nat.mod_lt x hs
  have b := Nat.mod_lt r hs
  unfold i1 d1
  obtain ⟨e1, e2⟩ := split_join (x / s) (Nat.mod_lt (x % s + r % s) hs)
  obtain ⟨e3, e4⟩ := split_join (x / s) (Nat.mod_lt (x % s + s - r % s) hs)
  rw [e1, e2, e3, e4, (add_rot a b).1, (add_rot a b).2, join_split]
  exact ⟨rfl, rfl⟩

theorem id2 (r : Nat) {x : Nat} (hx : x < s * s) : i2 s r (d2 s r x) = x ∧ d2 s r (i2 s r x) = x := by
  have a := Nat.div_lt_of_lt_mul hx
  have b := Nat.mod_lt r hs
  have m := Nat.mod_lt x hs
  unfold i2 d2
  obtain ⟨e1, e2⟩ := split_join ((x / s + r % s) % s) m
  obtain ⟨e3, e4⟩ := split_join ((x / s + s - r % s) % s) m
  rw [e1, e2, e3, e4, (add_rot a b).1, (add_rot a b).2, join_split]
  exact ⟨rfl, rfl⟩

theorem id3 (r x : Nat) : i3 s (d3 s r x) x = r ∧ d3 s (i3 s r x) x = r := by
  have a := Nat.mod_lt r hs
  have b := Nat.mod_lt x hs
  unfold i3 d3
  obtain ⟨e1, e2⟩ := split_join (r / s) (Nat.mod_lt (r % s + x % s) hs)
  obtain ⟨e3, e4⟩ := split_join (r / s) (Nat.mod_lt (r % s + s - x % s) hs)
  rw [e1, e2, e3, e4, (add_rot a b).1, (add_rot a b).2, join_split]
  exact ⟨rfl, rfl⟩
end inverse

/-! ### Programs -/

/-- The tag is empty in every record. -/
def TF (g : Geo) (M : Arr Rec) : Prop := Each (fun b => ∀ i, i < g.τ → b i = false) g.R g.W M

/-- The program `l` carries out `F` on every array of records without tags. -/
def Does (g : Geo) (tk tv : Arr Rec) (l : List Cmd) (F : Arr Rec → Arr Rec) : Prop :=
  ∀ (P : Nat → Cmd) (x0 : Int) (σ : Nat → Int → Nat → Dyn), Trace g tk tv P x0 σ → ∀ c M, Seg P c l → TF g M →
    Rep g x0 σ c M → TF g (F M) ∧ Rep g x0 σ (c + l.length) (F M)

theorem Does.comp {g : Geo} {tk tv : Arr Rec} {l l' : List Cmd} {F F' : Arr Rec → Arr Rec} (h : Does g tk tv l F)
    (h' : Does g tk tv l' F') : Does g tk tv (l ++ l') (fun M => F' (F M)) := by
  intro P x0 σ T c M sg t rep
  obtain ⟨t1, r1⟩ := h P x0 σ T c M sg.left t rep
  have := h' P x0 σ T (c + l.length) _ sg.right t1 r1
  rw [List.length_append, ← Nat.add_assoc]
  exact this

/-- Row rounds. -/
def hp (sn orf : Bool) : Nat → List Cmd
  | 0 => []
  | n + 1 => hp sn orf n ++ [.hce (odd n) sn orf]

/-- Column rounds. -/
def vp (g : Geo) (orf : Bool) : Nat → List Cmd
  | 0 => []
  | n + 1 => vp g orf n ++ vround g orf n

theorem hp_length (sn orf : Bool) (n : Nat) : (hp sn orf n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hp, List.length_append, ih, List.length_cons, List.length_nil]

theorem vp_length (g : Geo) (orf : Bool) (n : Nat) : (vp g orf n).length = n * (3 * g.H + 2) := by
  induction n with
  | zero => simp [vp]
  | succ n ih => simp only [vp, List.length_append, ih, vround_length, Nat.succ_mul]

section phases
variable {g : Geo} {tk tv : Arr Rec}

theorem hp_sort (ok : g.Ok) {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (T : Trace g tk tv P x0 σ) {c : Nat}
    {sn : Bool} {M : Arr Rec} (rep : Rep g x0 σ c M) : ∀ n, Seg P c (hp sn false n) →
      Rep g x0 σ (c + n) (hrounds (num g.kk) g.W sn M n) := by
  intro n
  induction n with
  | zero => intro _; exact rep
  | succ n ih =>
    intro sg
    have one := sg.right.one
    rw [hp_length] at one
    exact hce_sort T ok one (ih sg.left)

theorem vp_sort (ok : g.Ok) {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (T : Trace g tk tv P x0 σ) {c : Nat}
    {M : Arr Rec} (rep : Rep g x0 σ c M) : ∀ n, Seg P c (vp g false n) →
      Rep g x0 σ (c + n * (3 * g.H + 2)) (vrounds (num g.kk) g.R M n) := by
  intro n
  induction n with
  | zero => intro _; rw [Nat.zero_mul]; exact rep
  | succ n ih =>
    intro sg
    have next := sg.right
    rw [vp_length] at next
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact vce_sort T ok next (ih sg.left)

theorem does_hsort (ok : g.Ok) (sn : Bool) : Does g tk tv (hp sn false (g.W + 2)) (hsort (num g.kk) g.W sn) := by
  intro P x0 σ T c M sg t rep
  rw [hp_length]
  exact ⟨hsort_each _ ok.Weven sn t, hp_sort ok T rep _ sg⟩

theorem does_vsort (ok : g.Ok) : Does g tk tv (vp g false (g.R + 2)) (vsort (num g.kk) g.R) := by
  intro P x0 σ T c M sg t rep
  rw [vp_length]
  exact ⟨vsort_each _ t, vp_sort ok T rep _ sg⟩

/-- Write destinations into the tags. -/
def setT (g : Geo) (d : Nat → Nat → Nat) (M : Arr Rec) : Arr Rec := fun r x i =>
  if i < g.τ then bits g.τ (d r x) i else M r x i

def clrT (g : Geo) (M : Arr Rec) : Arr Rec := fun r x i => if i < g.τ then false else M r x i

def dest (s : Nat) (j : Fin 3) : Nat → Nat → Nat := if j = 0 then d1 s else if j = 1 then d2 s else d3 s

theorem tag_step {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (T : Trace g tk tv P x0 σ) {c : Nat} {j : Fin 3}
    (h : P c = .tag j) {M : Arr Rec} (rep : Rep g x0 σ c M) : Rep g x0 σ (c + 1) (setT g (dest g.s j) M) := by
  intro r x i hr hx hi
  obtain ⟨S, n, s, hS, _, _, e⟩ := T.step c (x0 + x) (r * g.H + i) (Geo.row_lt hr hi)
  rw [e, h, hS r x i hr hx hi rfl rfl]
  show (if decide (i < g.τ) = true then Stat.tg _ j else (σ c (x0 + x) (r * g.H + i)).bit) = _
  rw [rep r x i hr hx hi]
  unfold setT dest Stat.tg
  by_cases l : i < g.τ
  · rw [ifp (decide_eq_true l), ifp l]
    split
    · rfl
    · split <;> rfl
  · rw [ifn (by rw [decide_eq_false l]; decide), ifn l]

theorem clrT_step {P : Nat → Cmd} {x0 : Int} {σ : Nat → Int → Nat → Dyn} (T : Trace g tk tv P x0 σ) {c : Nat}
    (h : P c = .clrT) {M : Arr Rec} (rep : Rep g x0 σ c M) : Rep g x0 σ (c + 1) (clrT g M) := by
  intro r x i hr hx hi
  obtain ⟨S, n, s, hS, _, _, e⟩ := T.step c (x0 + x) (r * g.H + i) (Geo.row_lt hr hi)
  rw [e, h, hS r x i hr hx hi rfl rfl]
  show (if decide (i < g.τ) = true then false else (σ c (x0 + x) (r * g.H + i)).bit) = _
  rw [rep r x i hr hx hi]
  unfold clrT
  by_cases l : i < g.τ
  · rw [ifp (decide_eq_true l), ifp l]
  · rw [ifn (by rw [decide_eq_false l]; decide), ifn l]

theorem tag_num {d : Nat → Nat → Nat} {M : Arr Rec} {r x : Nat} (h : d r x < 2 ^ g.τ) : num g.τ (setT g d M r x) = d r x := by
  have e : num g.τ (setT g d M r x) = num g.τ (bits g.τ (d r x)) := num_congr fun i hi => ifp hi
  rw [e, num_bits_lt h]

theorem clr_set {d : Nat → Nat → Nat} {M : Arr Rec} {r x : Nat} (t : ∀ i, i < g.τ → M r x i = false) :
    (fun i => if i < g.τ then false else setT g d M r x i) = M r x := by
  funext i
  by_cases l : i < g.τ
  · rw [ifp l, t i l]
  · rw [ifn l]; exact ifn l

theorem tag_mono {a b : Rec} (h : num g.kk a ≤ num g.kk b) : num g.τ a ≤ num g.τ b :=
  num_le_of_le (Nat.le_trans g.tq g.qk) h

/-- A row permutation: tag, sort the rows, clear. -/
theorem does_permH (ok : g.Ok) (j : Fin 3) {e : Nat → Nat → Nat}
    (hd : ∀ r x, x < g.W → dest g.s j r x < g.W) (he : ∀ r x, x < g.W → e r x < g.W)
    (ed : ∀ r x, x < g.W → e r (dest g.s j r x) = x) (de : ∀ r x, x < g.W → dest g.s j r (e r x) = x) :
    Does g tk tv ([.tag j] ++ (hp false false (g.W + 2) ++ [.clrT])) (permH e) := by
  intro P x0 σ T c M sg t rep
  have s2 := sg.right
  have s3 := s2.right
  simp only [List.length_cons, List.length_nil, hp_length] at s2 s3
  have r1 := tag_step T sg.left.one rep
  have r2 := hp_sort ok T r1 _ s2.left
  have r3 := clrT_step T s3.one r2
  refine ⟨fun r x hr hx => t r _ hr (he r x hx), ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, hp_length]
  intro r x i hr hx hi
  rw [show c + (0 + 1 + (g.W + 2 + (0 + 1))) = c + (0 + 1) + (g.W + 2) + 1 by omega, r3 r x i hr hx hi]
  have same : ∀ y, pos g.W false r y = y := fun y => ifn (by simp)
  have moved : hrounds (num g.kk) g.W false (setT g (dest g.s j) M) (g.W + 2) r x = setT g (dest g.s j) M r (e r x) := by
    rw [hrounds_line (num g.kk) ok.Weven false _ _ r x hx, same]
    have := rounds_perm (key := num g.kk) (L := g.W) (a := fun p => setT g (dest g.s j) M r (pos g.W false r p))
      (tag := num g.τ) (d := dest g.s j r) (e := e r) (fun _ _ h => tag_mono h)
      (fun p hp => by show num g.τ (setT g _ M r (pos g.W false r p)) = _; rw [same]; exact tag_num (Nat.lt_of_lt_of_le (hd r p hp) ok.tagW))
      (he r) (ed r) (de r) (Nat.le_refl _) hx
    rw [this, same]
  show (if i < g.τ then false else hrounds (num g.kk) g.W false _ (g.W + 2) r x i) = _
  rw [moved]
  exact congrFun (clr_set (d := dest g.s j) (t r (e r x) hr (he r x hx))) i

/-- A column permutation: tag, sort the columns, clear. -/
theorem does_permV (ok : g.Ok) (j : Fin 3) {e : Nat → Nat → Nat}
    (hd : ∀ r x, r < g.R → dest g.s j r x < g.R) (he : ∀ r x, r < g.R → e r x < g.R)
    (ed : ∀ r x, r < g.R → e (dest g.s j r x) x = r) (de : ∀ r x, r < g.R → dest g.s j (e r x) x = r) :
    Does g tk tv ([.tag j] ++ (vp g false (g.R + 2) ++ [.clrT])) (permV e) := by
  intro P x0 σ T c M sg t rep
  have s2 := sg.right
  have s3 := s2.right
  simp only [List.length_cons, List.length_nil, vp_length] at s2 s3
  have r1 := tag_step T sg.left.one rep
  have r2 := vp_sort ok T r1 _ s2.left
  have r3 := clrT_step T s3.one r2
  refine ⟨fun r x hr hx => t _ x (he r x hr) hx, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, vp_length]
  intro r x i hr hx hi
  rw [show c + (0 + 1 + ((g.R + 2) * (3 * g.H + 2) + (0 + 1))) = c + (0 + 1) + (g.R + 2) * (3 * g.H + 2) + 1 by omega,
    r3 r x i hr hx hi]
  have moved : vrounds (num g.kk) g.R (setT g (dest g.s j) M) (g.R + 2) r x = setT g (dest g.s j) M (e r x) x := by
    rw [vrounds_line]
    exact rounds_perm (key := num g.kk) (L := g.R) (a := fun p => setT g (dest g.s j) M p x)
      (tag := num g.τ) (d := fun p => dest g.s j p x) (e := fun p => e p x) (fun _ _ h => tag_mono h)
      (fun p hp => tag_num (Nat.lt_of_lt_of_le (hd p x hp) ok.tagR))
      (fun p => he p x) (fun p => ed p x) (fun p => de p x) (Nat.le_refl _) hr
  show (if i < g.τ then false else vrounds (num g.kk) g.R _ (g.R + 2) r x i) = _
  rw [moved]
  exact congrFun (clr_set (d := dest g.s j) (t (e r x) x (he r x hr) hx)) i

/-! ### The program of the sort -/

def vsP (g : Geo) : List Cmd := vp g false (g.R + 2)
def hsP (g : Geo) (sn : Bool) : List Cmd := hp sn false (g.W + 2)
def prP (g : Geo) (j : Fin 3) : List Cmd := [.tag j] ++ (hp false false (g.W + 2) ++ [.clrT])
def pcP (g : Geo) (j : Fin 3) : List Cmd := [.tag j] ++ (vp g false (g.R + 2) ++ [.clrT])

def sortP (g : Geo) : List Cmd :=
  vsP g ++ (prP g 0 ++ (vsP g ++ (prP g 1 ++ (vsP g ++
    (hsP g false ++ (pcP g 2 ++ (hsP g false ++ (prP g 1 ++ (vsP g ++
      (hsP g true ++ (vsP g ++ (hsP g true ++ (vsP g ++ (hsP g true ++ (vsP g ++ hsP g true)))))))))))))))

theorem sortP_length (g : Geo) :
    (sortP g).length = 8 * ((g.R + 2) * (3 * g.H + 2)) + 9 * (g.W + 2) + 8 := by
  simp only [sortP, vsP, hsP, prP, pcP, List.length_append, hp_length, vp_length, List.length_cons, List.length_nil]
  omega

theorem does_sort (ok : g.Ok) : Does g tk tv (sortP g) (fullsort (num g.kk) g.s g.R) := by
  obtain ⟨ρ, hρ⟩ := ok.bands
  have v := does_vsort (tk := tk) (tv := tv) ok
  have h := fun sn => does_hsort (tk := tk) (tv := tv) ok sn
  have p1 : Does g tk tv (prP g 0) (permH (i1 g.s)) :=
    does_permH ok 0 (fun r x hx => d1_lt ok.s hx) (fun r x hx => i1_lt ok.s hx) (fun r x _ => (id1 ok.s r x).1)
      (fun r x _ => (id1 ok.s r x).2)
  have p2 : Does g tk tv (prP g 1) (permH (i2 g.s)) :=
    does_permH ok 1 (fun r x _ => d2_lt ok.s) (fun r x _ => i2_lt ok.s) (fun r x hx => (id2 ok.s r hx).1)
      (fun r x hx => (id2 ok.s r hx).2)
  have p3 : Does g tk tv (pcP g 2) (permV (i3 g.s)) :=
    does_permV ok 2 (fun r x hr => by rw [hρ] at hr ⊢; exact d3_lt ok.s hr)
      (fun r x hr => by rw [hρ] at hr ⊢; exact i3_lt ok.s hr) (fun r x _ => (id3 ok.s r x).1)
      (fun r x _ => (id3 ok.s r x).2)
  exact v.comp (p1.comp (v.comp (p2.comp (v.comp ((h false).comp (p3.comp ((h false).comp (p2.comp (v.comp
    ((h true).comp (v.comp ((h true).comp (v.comp ((h true).comp (v.comp (h true))))))))))))))))

#print axioms does_sort
end phases
end CA.Mesh
