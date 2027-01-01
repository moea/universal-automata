import U15Time
import InputWidth

/-! A polynomial bound on the moves of U15 for a source machine that stops
after `t` steps. The source machine has `N` states and the tape holds `s`
cells apart from the scanned one. A source step is at most `2s+5` steps of
the clockwise machine, each of these rotates a circular word once, and every
step of that word is one lookup of the interpreter. -/
namespace Stream15.Moves
open Rule54Lean Tag SourceMachine Kleene NW U15Scans U15Index U15Print
open U15Interpreter U15Layout U15BiTag Clockwise U15Universal
open CA.RadiusLower (size programLength)

/-! ### From the source machine to the circular word -/

theorem seek {S : Type} (M : Machine S) (i : S) (b : Bool) (xs : List Atom) (r : List C) :
    Steps (dirStep M) xs.length (.seek i b, xs.map C.data ++ .mark :: r)
      (.seek i b,.mark :: (r ++ xs.map C.data)) := by
  induction xs generalizing r with
  | nil => simpa using Steps.refl (f:=dirStep M) (Q.seek i b,C.mark :: r)
  | cons x xs ih =>
    apply Steps.next (b:=(.seek i b,xs.map C.data ++ .mark :: (r++[.data x])))
    · simp [dirStep,cwStep,program,Write.word,List.append_assoc]
    · have hh := ih (r++[.data x])
      simp [List.append_assoc] at hh ⊢
      exact hh

theorem carry {S : Type} (M : Machine S) (i : S) (xs : List Atom) (last prev : Atom) (r : List C) :
    Steps (dirStep M) (xs.length+1) (.carry i prev, xs.map C.data ++ .data last :: r)
      (.carry i last, r ++ (prev::xs).map C.data) := by
  induction xs generalizing r prev with
  | nil => exact .next (by simp [dirStep,cwStep,program,Write.word]) (.refl _)
  | cons x xs ih =>
    apply Steps.next (b:=(.carry i x,xs.map C.data ++ .data last :: (r++[.data prev])))
    · simp [dirStep,cwStep,program,Write.word,List.append_assoc]
    · have hh := ih x (r++[.data prev])
      simp [List.append_assoc] at hh ⊢
      exact hh

private theorem finishBit {S : Type} (M : Machine S) (j : S) (b : Bool) (xs : List Atom) :
    Steps (dirStep M) (xs.length+1) (.carry j (.bit b),.mark::xs.map C.data)
      (.seek j b,.mark::xs.map C.data) := by
  apply Steps.next (b:=(.seek j b,xs.map C.data++[C.mark]))
  · rfl
  · simpa using seek M j b xs []

private theorem finishBlank {S : Type} (M : Machine S) (j : S) (xs : List Atom) :
    Steps (dirStep M) (xs.length+2) (.carry j .boundary,.mark::xs.map C.data)
      (.seek j false,.mark::(xs++[Atom.boundary]).map C.data) := by
  apply Steps.next (b:=(.seek j false,xs.map C.data++[.data .boundary,.mark]))
  · rfl
  · have hh := seek M j false (xs++[.boundary]) []
    rw [List.length_append,show ([Atom.boundary]).length=1 from rfl] at hh
    simp [List.map_append,List.append_assoc] at hh ⊢
    exact hh

private theorem getRight {S : Type} (M : Machine S) (j : S) (b : Bool) (xs : List Atom) :
    Steps (dirStep M) (xs.length+1) (.fetch j, .data (.bit b) :: xs.map C.data)
      (.seek j b,.mark::xs.map C.data) := by
  apply Steps.next (b:=(.seek j b,xs.map C.data++[C.mark]))
  · rfl
  · simpa using seek M j b xs []

private theorem getBlank {S : Type} (M : Machine S) (j : S) (xs : List Atom) :
    Steps (dirStep M) (xs.length+1) (.fetch j, .data .boundary :: xs.map C.data)
      (.seek j false,.mark::.data .boundary::xs.map C.data) := by
  apply Steps.next (b:=(.seek j false,xs.map C.data++[.mark,.data .boundary]))
  · rfl
  · simpa using seek M j false xs [.data .boundary]

/-- One source step in at most `2s+5` steps of the clockwise machine. -/
theorem source_step {S : Type} (M : Machine S) (i : S) (t : Tape) (m : Move S)
    (h : M i t.head = some m) :
    ∃ n, n ≤ 2*size t+5 ∧ Steps (dirStep M) n (Clockwise.code i t)
      (Clockwise.code m.next (moveHead (writeCell t m.write) m.dir)) := by
  rcases t with ⟨l,b,r⟩
  rcases m with ⟨w,d,j⟩
  cases d with
  | right =>
    have first : dirStep M (Clockwise.code i ⟨l,b,r⟩) =
        some (.fetch j, (around ⟨l,b,r⟩).map C.data ++ [.data (.bit w)]) := by
      simp [dirStep,Clockwise.code,cwStep,program,h,Write.word]
    cases r with
    | nil =>
      have hh := getBlank M j (l.reverse.map Atom.bit ++ [.bit w])
      refine ⟨(l.reverse.map Atom.bit ++ [Atom.bit w]).length+1+1,?_,.next first ?_⟩
      · simp [size]; omega
      · simp only [Clockwise.code,around,writeCell,moveHead,List.map_append,List.map_nil,List.nil_append,
          List.map_cons,List.cons_append,List.headD_nil,List.tail_nil,List.reverse_cons] at hh ⊢
        exact hh
    | cons s rs =>
      have hh := getRight M j s (rs.map Atom.bit ++ [.boundary] ++ l.reverse.map Atom.bit ++ [.bit w])
      refine ⟨(rs.map Atom.bit ++ [Atom.boundary] ++ l.reverse.map Atom.bit ++ [Atom.bit w]).length+1+1,?_,.next first ?_⟩
      · simp [size]; omega
      · simp only [Clockwise.code,around,writeCell,moveHead,List.map_append,List.map_nil,List.nil_append,
          List.map_cons,List.cons_append,List.headD_cons,List.tail_cons,List.reverse_cons,
          List.append_assoc] at hh ⊢
        exact hh
  | left =>
    have first : dirStep M (Clockwise.code i ⟨l,b,r⟩) =
        some (.carry j (.bit w), (around ⟨l,b,r⟩).map C.data ++ [C.mark]) := by
      simp [dirStep,Clockwise.code,cwStep,program,h,Write.word]
    cases l with
    | nil =>
      have h1 := carry M j (r.map Atom.bit) .boundary (.bit w) [.mark]
      have h2 := finishBlank M j (.bit w::r.map Atom.bit)
      have len : (Atom.bit w::r.map Atom.bit).length = r.length+1 := by simp
      have len' : (r.map Atom.bit).length = r.length := by simp
      rw [len] at h2
      rw [len'] at h1
      refine ⟨(r.length+1)+(r.length+1+2)+1,?_,.next first ?_⟩
      · simp [size]; omega
      · have h12 := h1.trans h2
        simpa only [Clockwise.code,around,writeCell,moveHead,List.map_append,List.map_nil,List.nil_append,
          List.map_cons,List.cons_append,List.headD_nil,List.tail_nil,List.reverse_nil,List.append_nil,
          List.append_assoc] using h12
    | cons a as =>
      let xs := r.map Atom.bit ++ [.boundary] ++ as.reverse.map Atom.bit
      have h1 := carry M j xs (.bit a) (.bit w) [.mark]
      have h2 := finishBit M j a (.bit w::xs)
      have len : xs.length = r.length+1+as.length := by simp [xs]; omega
      rw [List.length_cons,len] at h2
      rw [len] at h1
      refine ⟨(r.length+1+as.length+1)+(r.length+1+as.length+1+1)+1,?_,.next first ?_⟩
      · simp [size]; omega
      · have h12 := h1.trans h2
        simpa only [Clockwise.code,around,writeCell,moveHead,xs,List.map_append,List.map_nil,List.nil_append,
          List.map_cons,List.cons_append,List.headD_cons,List.tail_cons,List.reverse_cons,
          List.append_assoc] using h12

theorem size_step {S : Type} (t : Tape) (m : Move S) :
    size (moveHead (writeCell t m.write) m.dir) ≤ size t+1 := by
  rcases t with ⟨l,b,r⟩
  cases m.dir <;> simp only [size,writeCell,moveHead,List.length_cons,List.length_tail] <;> omega

theorem rotate {A E : Type} (p : BiProgram A E) (xs : List A) (q acc : BiWord A E) :
    Steps (biStep p) xs.length (xs.map .inl ++ q ++ acc) (q++acc++xs.map .inl) := by
  induction xs generalizing acc with
  | nil => simpa using Steps.refl (f:=biStep p) (q++acc)
  | cons x xs ih =>
    apply Steps.next (b:=xs.map .inl ++ q ++ (acc++[.inl x]))
    · simp [biStep,List.append_assoc]
    · have hh := ih (acc++[.inl x])
      simpa only [List.map_cons,List.append_assoc,List.cons_append,List.nil_append] using hh

theorem clockwise_time {A E : Type} (p : BiProgram A E) {v u : E × List A}
    (h : cwStep p v = some u) :
    u.2.length ≤ v.2.length+1 ∧ Steps (biStep p) (u.2.length+1) (marker v) (marker u) := by
  rcases v with ⟨e,xs⟩
  cases xs with
  | nil => simp [cwStep] at h
  | cons a xs =>
    cases hp : p e a with
    | none => simp [cwStep,hp] at h
    | some v =>
      rcases v with ⟨w,j⟩
      have hu : (j,xs++w.word) = u := by simpa [cwStep,hp] using h
      subst u
      have lw : w.word.length ≤ 2 := by cases w <;> simp [Write.word]
      refine ⟨by simp only [List.length_append,List.length_cons]; omega,?_⟩
      apply Steps.next (b:=xs.map .inl ++ w.word.map .inl ++ [.inr j])
      · simp [marker,biStep,hp]
      · have hh := rotate p (xs++w.word) [.inr j] []
        simpa only [marker,List.map_append,List.append_assoc,List.append_nil,List.cons_append,
          List.nil_append] using hh

/-- A run of the clockwise machine as a run of the circular word. -/
theorem lift_clockwise {S : Type} {M : Machine S} {k : Nat} {u v : Q S × List C}
    (h : Steps (dirStep M) k u v) (L : Nat) (fit : u.2.length+k ≤ L) :
    ∃ n, n ≤ k*(L+1) ∧ Steps (biStep (program M)) n (marker u) (marker v) := by
  induction h with
  | refl => exact ⟨0,Nat.zero_le _,.refl _⟩
  | @next k a b c hs _ ih =>
    obtain ⟨g,r⟩ := clockwise_time (program M) hs
    obtain ⟨n,hn,t⟩ := ih (by omega)
    exact ⟨b.2.length+1+n,by rw [Nat.succ_mul]; omega,r.trans t⟩

def letter {A E : Type} : Sum A E → Sum A (Option E)
  | .inl a => .inl a
  | .inr e => .inr (some e)

theorem encoding_eq {S : Type} (i : S) (t : Tape) :
    nwEncoding i t = (marker (Clockwise.code i t)).map letter := by
  rw [nwEncoding_form]
  simp [marker,Clockwise.code,List.map_map,Function.comp_def,letter]

theorem total_step {A E : Type} (p : BiProgram A E) {w v : BiWord A E} (h : biStep p w = some v) :
    biStep (totalProgram p) (w.map letter) = some (v.map letter) := by
  cases w with
  | nil => simp [biStep] at h
  | cons z zs =>
    cases z with
    | inl a => simp [biStep] at h; subst v; simp [biStep,letter,List.map_append]
    | inr e =>
      cases zs with
      | nil => simp [biStep] at h
      | cons x xs =>
        cases x with
        | inr f => simp [biStep] at h
        | inl a =>
          cases hp : p e a with
          | none => simp [biStep,hp] at h
          | some pair =>
            rcases pair with ⟨w,j⟩
            simp [biStep,hp] at h; subst v
            simp [biStep,totalProgram,hp,letter,List.map_append,Function.comp_def]

theorem total_steps {A E : Type} (p : BiProgram A E) {n : Nat} {w v : BiWord A E}
    (h : Steps (biStep p) n w v) :
    Steps (biStep (totalProgram p)) n (w.map letter) (v.map letter) := by
  induction h with
  | refl => exact .refl _
  | next hs _ ih => exact .next (total_step p hs) ih

private theorem square {u v : Nat} (h : u ≤ v) : (2*u+5)*(3*u+8) ≤ 6*((v+3)*(v+3)) := by
  have e : (2*u+5)*(3*u+8) ≤ 6*((u+3)*(u+3)) := by
    have a : (2*u+5)*(3*u+8) = 6*(u*u)+31*u+40 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm u]
      omega
    have b : (u+3)*(u+3) = u*u+6*u+9 := by
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    rw [a,b]
    omega
  exact Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))

/-- The circular word reaches its halting form after polynomially many steps. -/
theorem word_time {N : Nat} (M : Machine (Fin N)) (t U : Nat) (z : Fin N × Tape)
    (stop : StopsIn (sourceStep M) t z) (fit : size z.2+t ≤ U) :
    ∃ k xs, k ≤ 6*((t+1)*((U+3)*(U+3))) ∧
      Steps (biStep (totalProgram (program M))) k (nwEncoding z.1 z.2) (.inr none :: xs) := by
  induction stop with
  | @stop z h =>
    rcases z with ⟨i,t⟩
    have hm : M i t.head = none := by
      cases hm : M i t.head with
      | none => rfl
      | some w => simp [sourceStep,hm] at h
    let a := (around t).map C.data
    let p := totalProgram (program M)
    have hs : biStep p (nwEncoding i t) = some ((a ++ [C.mark]).map Sum.inl ++ [.inr none]) := by
      rw [encoding_eq]
      simp [marker,Clockwise.code,p,a,biStep,totalProgram,program,hm,List.map_append,
        Function.comp_def,letter,Write.word,List.append_assoc]
    have hr := rotate p (a++[C.mark]) [.inr none] []
    have len : (a++[C.mark]).length = size t+2 := by
      simp [a,around,size]; omega
    rw [len] at hr
    refine ⟨size t+2+1,(a++[C.mark]).map .inl,?_,.next hs (by simpa using hr)⟩
    have sq := square (Nat.le_refl U)
    have big : 5*(3*U+8) ≤ (2*U+5)*(3*U+8) := Nat.mul_le_mul_right _ (by omega)
    change size t+0 ≤ U at fit
    rw [Nat.zero_add,Nat.one_mul]
    omega
  | @more z y n h _ ih =>
    rcases z with ⟨i,t⟩
    cases hm : M i t.head with
    | none => simp [sourceStep,hm] at h
    | some m =>
      simp [sourceStep,hm] at h
      subst y
      change size t+(n+1) ≤ U at fit
      obtain ⟨c,hc,run⟩ := source_step M i t m hm
      have len : (Clockwise.code i t).2.length = size t+2 := by
        simp [Clockwise.code,around,size]; omega
      obtain ⟨b,hb,tag⟩ := lift_clockwise run (3*size t+7) (by omega)
      obtain ⟨k,xs,hk,rest⟩ := ih (by have := size_step t m; simp only; omega)
      have one := total_steps (program M) tag
      rw [←encoding_eq,←encoding_eq] at one
      refine ⟨b+k,xs,?_,one.trans rest⟩
      have sq := square (show size t ≤ U by omega)
      have mono : c*(3*size t+7+1) ≤ (2*size t+5)*(3*size t+8) := Nat.mul_le_mul hc (Nat.le_refl _)
      rw [Nat.succ_mul (n+1)]
      omega

/-! ### From the circular word to the interpreter -/

section
variable {A E : Type} [DecidableEq A] [DecidableEq E] (as : List A) (es : List E)

theorem nA_le (a : A) (h : a ∈ as) : nA as a + 10 ≤ 10*as.length+3 := by
  have := List.idxOf_lt_length_of_mem h
  unfold nA
  omega

omit [DecidableEq A] in
theorem nE_le (e : E) (h : e ∈ es) : nE as es e ≤ 10*(as.length*es.length) := by
  have := List.idxOf_lt_length_of_mem h
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

omit [DecidableEq A] [DecidableEq E] in
theorem nH_eq : nH as es = 10*(as.length*es.length)+10*as.length+3 := by
  unfold nH
  rw [Nat.mul_succ]
  omega

variable (hall : ∀ a, a ∈ as) (heall : ∀ e, e ∈ es)
include hall heall

theorem frame_le (x : Sum A (Option E)) : (frame as es x).length ≤ nH as es+2 := by
  have h := nH_eq as es
  cases x with
  | inl a =>
    have := nA_le as a (hall a)
    simp only [frame,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  | inr e =>
    cases e with
    | none =>
      simp only [frame,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
    | some e =>
      have := nE_le as es e (heall e)
      simp only [frame,List.length_replicate]
      omega

theorem frames_le (w : BiWord A (Option E)) : (frames as es w).length ≤ w.length*(nH as es+2) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons x w ih =>
    have := frame_le as es hall heall x
    rw [show frames as es (x::w) = frame as es x ++ frames as es w from rfl,List.length_append,
      List.length_cons,Nat.succ_mul]
    omega

theorem rotOp_le (a : A) : (rotOp as es a).length ≤ 3*(nH as es+2) := by
  have := frame_le as es hall heall (.inl a)
  simp only [rotOp,List.length_tail]
  omega

theorem pairOp_le (p : BiProgram A E) (e : E) (a : A) :
    (pairOp as es p e a).length ≤ 3*(nH as es+2) := by
  have h := frames_le as es hall heall ((pairOut p e a).1.word.map Sum.inl ++ [Sum.inr (pairOut p e a).2])
  have lw : (pairOut p e a).1.word.length ≤ 2 := by
    cases (pairOut p e a).1 <;> simp [Write.word]
  have le : ((pairOut p e a).1.word.map (Sum.inl (β:=Option E)) ++ [Sum.inr (pairOut p e a).2]).length ≤ 3 := by
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  have g := Nat.mul_le_mul_right (nH as es+2) le
  simp only [pairOp,output,List.length_tail]
  omega

/-- Time of one lookup, with a bound for every quantity it depends on. -/
def lookup (P G L : Nat) : Nat :=
  blockTime (nH as es) (3*(nH as es+2)) (P+G+1+nH as es) (L*(nH as es+2))

theorem one_step (ha : 0 < as.length) (p : BiProgram A E) {w v : BiWord A (Option E)}
    (h : biStep (totalProgram p) w = some v) (g G L : Nat) (hg : g ≤ G) (hL : w.length ≤ L) :
    v.length ≤ w.length+1 ∧ ∃ g' n, g' ≤ g+nH as es+1 ∧
      n ≤ lookup as es (U15Layout.code (entries as es p)).length G L ∧
      Steps (tmStep u15) n (state as es p g w) (state as es p g' v) := by
  have hN := nH_eq as es
  -- the common part of both cases
  have core (k : Nat) (hk : k ≤ nH as es) (w' : BiWord A (Option E)) (hw : w'.length ≤ L)
      (op : List Bool) (ho : op.length ≤ 3*(nH as es+2))
      (sel : ∃ l r, entries as es p = l++op::r ∧ k=10*l.length+3) :
      ∃ n, n ≤ lookup as es (U15Layout.code (entries as es p)).length G L ∧ Steps (tmStep u15) n
        (canonical (U15Layout.code (entries as es p)) g (List.replicate k false++[true,true]++frames as es w'))
        (canonical (U15Layout.code (entries as es p)) (g+k+1) (frames as es w'++false::op)) := by
    obtain ⟨l,r,he,rfl⟩ := sel
    have hs : ∀ x ∈ l++op::r, U15Layout.fits x := by rw [←he]; exact all_fit as es p
    have d := dispatch l r op (frames as es w') g (fun x hm => hs _ (by simp [hm])) (hs _ (by simp))
      (tail_starts as es ha w' op)
    dsimp only at d
    rw [←he] at d
    obtain ⟨n,hn,run⟩ := d
    refine ⟨n,Nat.le_trans hn (blockTime_mono hk ho (by omega) ?_),run⟩
    exact Nat.le_trans (frames_le as es hall heall w') (Nat.mul_le_mul_right _ hw)
  cases w with
  | nil => simp [biStep] at h
  | cons z zs =>
    rw [List.length_cons] at hL
    cases z with
    | inl a =>
      simp [biStep] at h
      subst v
      have small := nA_le as a (hall a)
      obtain ⟨l,r,he,hn⟩ := splitIndex as a (hall a)
      obtain ⟨n,hn,run⟩ := core (nA as a) (by omega) zs (by omega) (rotOp as es a)
        (rotOp_le as es hall heall a) (by
          let op := rotOp as es
          let rows := es.flatMap (fun e=>as.map (pairOp as es p e))
          refine ⟨l.map op,r.map op++rows,?_,by simp [hn,nA]⟩
          change as.map op++rows=_
          rw [show as.map op=(l++a::r).map op from congrArg (List.map op) he,List.map_append]
          simp [op,List.append_assoc])
      refine ⟨by simp,g+nA as a+1,n,by omega,hn,?_⟩
      have h1 : frames as es (.inl a::zs) = List.replicate (nA as a) false++[true,true]++frames as es zs := by
        simp [frames,frame,List.append_assoc]
      have h2 : frames as es (zs++[.inl a]) = frames as es zs ++ false::rotOp as es a := by
        simp only [frames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,firstA]
      change Steps _ _ (canonical _ _ _) (canonical _ _ _)
      rwa [h1,h2]
    | inr j =>
      cases zs with
      | nil => simp [biStep] at h
      | cons b xs =>
        cases b with
        | inr i => simp [biStep] at h
        | inl a =>
          cases j with
          | none => simp [biStep,totalProgram] at h
          | some e =>
            have hp : totalProgram p (some e) a = some (pairOut p e a) := rfl
            simp [biStep,hp] at h
            subst v
            rw [List.length_cons] at hL
            have small := nA_le as a (hall a)
            have smallE := nE_le as es e (heall e)
            obtain ⟨al,ar,hal,han⟩ := splitIndex as a (hall a)
            obtain ⟨el,er,hel,hen⟩ := splitIndex es e (heall e)
            let row := fun j => as.map (pairOp as es p j)
            let head' := as.map (rotOp as es)
            have sel : ∃ l r, entries as es p = l++pairOp as es p e a::r ∧
                nE as es e+nA as a=10*l.length+3 := by
              refine ⟨head'++el.flatMap row++al.map (pairOp as es p e),
                ar.map (pairOp as es p e)++er.flatMap row,?_,?_⟩
              · change head'++es.flatMap row=_
                rw [show es.flatMap row=(el++e::er).flatMap row from congrArg (List.flatMap row) hel,
                  List.flatMap_append,List.flatMap_cons]
                have heq : row e = al.map (pairOp as es p e) ++
                    pairOp as es p e a::ar.map (pairOp as es p e) := by
                  change as.map _=_
                  rw [hal,List.map_append]; rfl
                rw [heq]
                simp only [List.append_assoc,List.cons_append]
              · simp only [row,head',List.length_append,List.length_map,rows_length,han,hen,nE,nA,
                  Nat.mul_succ]
                omega
            obtain ⟨n,hn,run⟩ := core (nE as es e+nA as a) (by omega) xs (by omega) (pairOp as es p e a)
              (pairOp_le as es hall heall p e a) sel
            have lw : (pairOut p e a).1.word.length ≤ 2 := by
              cases (pairOut p e a).1 <;> simp [Write.word]
            refine ⟨?_,g+(nE as es e+nA as a)+1,n,by omega,hn,?_⟩
            · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
              omega
            have h1 : frames as es (.inr (some e):: .inl a::xs) =
                List.replicate (nE as es e+nA as a) false++[true,true]++frames as es xs := by
              simp only [frames,List.flatMap_cons,frame,← List.replicate_append_replicate,List.append_assoc]
            have h2 : frames as es (xs++((pairOut p e a).1.word.map .inl++[.inr (pairOut p e a).2])) =
                frames as es xs++false::pairOp as es p e a := by
              have hf := firstOut as es (pairOut p e a)
              simp only [frames,output,List.flatMap_append,pairOp] at hf ⊢
              rw [←hf]
            change Steps _ _ (canonical _ _ _) (canonical _ _ _)
            rwa [h1,h2]

theorem many_steps (ha : 0 < as.length) (p : BiProgram A E) {k : Nat} {w v : BiWord A (Option E)}
    (h : Steps (biStep (totalProgram p)) k w v) (g G L : Nat)
    (hg : g+k*(nH as es+1) ≤ G) (hL : w.length+k ≤ L) :
    v.length ≤ L ∧ ∃ g' n, g' ≤ G ∧
      n ≤ k*lookup as es (U15Layout.code (entries as es p)).length G L ∧
      Steps (tmStep u15) n (state as es p g w) (state as es p g' v) := by
  induction h generalizing g with
  | refl => exact ⟨by omega,g,0,by omega,Nat.zero_le _,.refl _⟩
  | @next k a b c hs _ ih =>
    rw [Nat.succ_mul] at hg
    obtain ⟨len,g1,n1,hg1,hn1,r1⟩ := one_step as es hall heall ha p hs g G L (by omega) (by omega)
    obtain ⟨last,g2,n2,hg2,hn2,r2⟩ := ih g1 (by omega) (by omega)
    exact ⟨last,g2,n1+n2,hg2,by rw [Nat.succ_mul]; omega,r1.trans r2⟩

/-- From the start of the circular word to the undefined transition of U15. -/
theorem machine_time (ha : 0 < as.length) (p : BiProgram A E) {k : Nat} {w xs : BiWord A (Option E)}
    (h : Steps (biStep (totalProgram p)) k w (.inr none :: xs)) :
    ∃ n, n ≤ (k+1)*lookup as es (U15Layout.code (entries as es p)).length (k*(nH as es+1)) (w.length+k) ∧
      StopsIn (tmStep u15) n (state as es p 0 w) := by
  obtain ⟨len,g,n,hg,hn,run⟩ := many_steps as es hall heall ha p h 0 (k*(nH as es+1)) (w.length+k)
    (by omega) (Nat.le_refl _)
  obtain ⟨t,z,ht,last,stop⟩ := terminal (entries as es p) (all_fit as es p) (frames as es xs) g
  have e : 10*(entries as es p).length+3 = nH as es := by rw [entries_length]; rfl
  rw [e] at ht last
  have last' : Steps (tmStep u15) t (state as es p g (.inr none::xs)) z := by
    simpa only [state,frames,List.flatMap_cons,frame,List.append_assoc] using last
  refine ⟨n+(t+0),?_,run.stops (last'.stops (.stop stop))⟩
  have bt : t ≤ lookup as es (U15Layout.code (entries as es p)).length (k*(nH as es+1)) (w.length+k) := by
    refine Nat.le_trans ht (blockTime_mono (Nat.le_refl _) (Nat.zero_le _) (by omega) ?_)
    refine Nat.le_trans (frames_le as es hall heall xs) (Nat.mul_le_mul_right _ ?_)
    rw [List.length_cons] at len
    omega
  rw [Nat.succ_mul]
  omega

/-- The program is at most as long as its table of entries requires. -/
theorem code_le (p : BiProgram A E) : (U15Layout.code (entries as es p)).length ≤
    (as.length*(es.length+1))*(6*(nH as es+2)+12)+3 := by
  have each : ∀ op ∈ entries as es p, op.length ≤ 3*(nH as es+2) := by
    intro op h
    simp only [entries,List.mem_append,List.mem_map,List.mem_flatMap] at h
    rcases h with ⟨a,_,rfl⟩ | ⟨e,_,a,_,rfl⟩
    · exact rotOp_le as es hall heall a
    · exact pairOp_le as es hall heall p e a
  have tab : ∀ ops : List (List Bool), (∀ op ∈ ops, op.length ≤ 3*(nH as es+2)) →
      (table ops).length ≤ ops.length*(6*(nH as es+2)+12) := by
    intro ops
    induction ops with
    | nil => intro _; exact Nat.zero_le _
    | cons op ops ih =>
      intro h
      have t := ih (fun x hx => h x (.tail _ hx))
      have o := h op (.head _)
      have b := body_length op
      rw [table,List.length_append,block,List.length_append,List.length_replicate,List.length_cons,
        Nat.succ_mul]
      omega
  have t := tab _ each
  rw [entries_length] at t
  rw [U15Layout.code,List.length_append,List.length_replicate]
  omega
end

/-! ### The explicit polynomial -/

theorem controls_length (N : Nat) : (controls N).length = 6*N := by
  have h : ∀ l : List (Fin N), (l.flatMap row).length = 6*l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp only [row,List.length_cons,List.length_nil]
      omega
  rw [controls,h,List.length_finRange]

theorem nH_le {N : Nat} (pos : 0 < N) : nH alphabet (controls N) ≤ 283*N := by
  rw [nH_eq,controls_length,show alphabet.length=4 from rfl]
  omega

theorem program_le {N : Nat} (M : Machine (Fin N)) (pos : 0 < N) : programLength M ≤ 2^16*(N*N) := by
  have h := code_le alphabet (controls N) alphabet_mem controls_mem (program M)
  have n := nH_le pos
  rw [controls_length,show alphabet.length=4 from rfl] at h
  have a : 4*(6*N+1) ≤ 28*N := by omega
  have b : 6*(nH alphabet (controls N)+2)+12 ≤ 1722*N := by omega
  have c := Nat.mul_le_mul a b
  have d : 28*N*(1722*N) = 48216*(N*N) := by
    rw [Nat.mul_mul_mul_comm]
  have e : N ≤ N*N := Nat.le_mul_of_pos_left _ pos
  unfold programLength
  omega

/-- **Polynomially many moves of U15.** If a machine with `N` states stops
after `t` steps on a tape with `s` cells beside the scanned one, then U15
stops on the compiled input after at most `2^32 N^3 (t+1)^2 (s+t+3)^4` moves. -/
theorem moves {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) (t : Nat)
    (stop : StopsIn (sourceStep M) t z) :
    ∃ m, m ≤ 2^32*((N*N*N)*(((t+1)*((size z.2+t+3)*(size z.2+t+3)))*
        ((t+1)*((size z.2+t+3)*(size z.2+t+3))))) ∧
      StopsIn (tmStep u15) m (compile M 0 z) := by
  have pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) z.1.isLt
  obtain ⟨k,xs,hk,run⟩ := word_time M t (size z.2+t) z stop (Nat.le_refl _)
  obtain ⟨m,hm,halt⟩ := machine_time alphabet (controls N) alphabet_mem controls_mem (by decide)
    (program M) run
  refine ⟨m,Nat.le_trans hm ?_,halt⟩
  have len : (nwEncoding z.1 z.2).length = size z.2+3 := by
    rw [nwEncoding_form]
    simp [around,size]; omega
  rw [len]
  have hP := program_le M pos
  unfold programLength at hP
  have hn := nH_le pos
  generalize (U15Layout.code (entries alphabet (controls N) (program M))).length = P at hP ⊢
  have sq : size z.2+t+3 ≤ (size z.2+t+3)*(size z.2+t+3) := Nat.le_mul_of_pos_left _ (by omega)
  have nine : 3*3 ≤ (size z.2+t+3)*(size z.2+t+3) := Nat.mul_le_mul (by omega) (by omega)
  have up : (size z.2+t+3)*(size z.2+t+3) ≤ (t+1)*((size z.2+t+3)*(size z.2+t+3)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  generalize (t+1)*((size z.2+t+3)*(size z.2+t+3)) = K at hk up ⊢
  unfold lookup blockTime
  generalize nH alphabet (controls N) = H at hn ⊢
  have f1 : H+3*(H+2)+1 ≤ 1139*N := by omega
  have g1 : k*(H+1) ≤ 6*K*(284*N) := Nat.mul_le_mul hk (by omega)
  have g2 : (size z.2+3+k)*(H+2) ≤ 7*K*(285*N) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : 6*K*(284*N) = 1704*(N*K) := by rw [Nat.mul_mul_mul_comm,Nat.mul_comm K N]
  have e2 : 7*K*(285*N) = 1995*(N*K) := by rw [Nat.mul_mul_mul_comm,Nat.mul_comm K N]
  rw [e1] at g1
  rw [e2] at g2
  have n1 : N*K ≤ N*N*K := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos)
  have n2 : N*N*9 ≤ N*N*K := Nat.mul_le_mul_left _ (by omega)
  have n3 : N ≤ N*N := Nat.le_mul_of_pos_left _ pos
  have f2 : 12*(P+k*(H+1)+1+H+(size z.2+3+k)*(H+2)+3*(H+2))+45 ≤ 2^18*(N*N*K) := by omega
  have f := Nat.mul_le_mul f1 f2
  have g := Nat.mul_le_mul (show k+1 ≤ 7*K by omega) f
  refine Nat.le_trans g ?_
  have e : 7*K*(1139*N*(2^18*(N*N*K))) = (7*1139*2^18)*((N*N*N)*(K*K)) := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [e]
  exact Nat.mul_le_mul_right _ (by decide)

/-- The length of the first word is polynomial as well. -/
theorem width_le {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    (Stream15.input M z).row.length+2 ≤ 2^18*(N*N)+48*size z.2 := by
  have pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) z.1.isLt
  have h := CA.RadiusLower.input_width M z.1 z.2
  have p := program_le M pos
  have n3 : N ≤ N*N := Nat.le_mul_of_pos_left _ pos
  have one : 1 ≤ N*N := Nat.mul_pos pos pos
  unfold CA.RadiusLower.bound at h
  rw [controls_length] at h
  change (Stream15.input M (z.1,z.2)).row.length+2 ≤ _
  omega

#print axioms word_time
#print axioms machine_time
#print axioms moves
#print axioms width_le
end Stream15.Moves
