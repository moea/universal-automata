import Engine

/-! What the interpreter's halting configuration says about the source machine.

The compiled interpreter simulates a bi-tag system in which the source tape is
a circular word and the source state is a control letter. When the source
machine stops, the control letter is replaced by the halt letter. Two facts
follow, both proved here from the pinned compiler.

* `lost`: two inputs of one four-state machine stop in different source
  states on the same tape, and the interpreter stops in the same
  configuration for both. So no function of the interpreter's halting
  configuration returns the source state.
* `tape_at_halt`: the row of the interpreter's halting frame determines the
  source tape on both sides of the head, through the explicit map `readTape`. -/
namespace Stream15.Value
open Rule54Lean Tag SourceMachine Kleene NW U15Scans U15Index U15Print
open U15Interpreter U15Layout U15BiTag Clockwise U15Universal

variable {n : Nat}

abbrev Word (n : Nat) := BiWord C (Option (Q (Fin n)))

/-- Cells that one bi-tag step of the compiled program turns into garbage. -/
def cost : Word n → Nat
  | .inl a :: _ => nA alphabet a + 1
  | .inr (some e) :: .inl a :: _ => nE alphabet (controls n) e + nA alphabet a + 1
  | _ => 0

theorem step_cost (M : Machine (Fin n)) {w v : Word n}
    (h : biStep (totalProgram (program M)) w = some v) (g : Nat) :
    Positive (tmStep u15) (state alphabet (controls n) (program M) g w)
      (state alphabet (controls n) (program M) (g+cost w) v) := by
  cases w with
  | nil => simp [biStep] at h
  | cons z zs =>
    cases z with
    | inl a =>
      simp [biStep] at h; subst v
      exact rotate_machine alphabet (controls n) (by decide) (program M) g a (alphabet_mem a) zs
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
            have hp : totalProgram (program M) (some e) a =
                some (pairOut (program M) e a) := rfl
            simp [biStep,hp] at h; subst v
            simpa [cost,List.append_assoc,Nat.add_assoc] using
              pair_machine alphabet (controls n) (by decide) (program M) g e a
                (controls_mem e) (alphabet_mem a) xs

/-- Run the bi-tag system for at most `k` steps and add up the garbage. -/
def walk (M : Machine (Fin n)) : Nat → Nat × Word n → Nat × Word n
  | 0, x => x
  | k+1, x =>
    match biStep (totalProgram (program M)) x.2 with
    | none => x
    | some v => walk M k (x.1+cost x.2,v)

theorem walk_reaches (M : Machine (Fin n)) (k : Nat) (x : Nat × Word n) :
    Reaches (tmStep u15) (state alphabet (controls n) (program M) x.1 x.2)
      (state alphabet (controls n) (program M) (walk M k x).1 (walk M k x).2) := by
  induction k generalizing x with
  | zero => exact .refl _
  | succ k ih =>
    unfold walk
    cases h : biStep (totalProgram (program M)) x.2 with
    | none => exact .refl _
    | some v =>
      obtain ⟨y,hy,hr⟩ := step_cost M h x.1
      exact .next hy (reaches_trans hr (ih (x.1+cost x.2,v)))

/-- States 0 and 3 copy the scanned bit and move right, to states 2 and 1.
States 1 and 2 stop. -/
def twin : Machine (Fin 4) := fun s b =>
  if s = 0 then some ⟨b,.right,2⟩ else if s = 3 then some ⟨b,.right,1⟩ else none

def blank : Tape := ⟨[],false,[]⟩
def moved : Tape := ⟨[false],false,[]⟩
def rest : Word 4 := [.inl (.data .boundary),.inl (.data (.bit false)),.inl .mark]

theorem walk_zero : walk twin 15 (0,nwEncoding 0 blank) = (1940,.inr none :: rest) := by
  decide +kernel

theorem walk_three : walk twin 15 (0,nwEncoding 3 blank) = (1940,.inr none :: rest) := by
  decide +kernel

/-- **The source state is lost.** -/
theorem lost : ∃ y : Config State,
    sourceStep twin (0,blank) = some (2,moved) ∧ sourceStep twin (2,moved) = none ∧
    sourceStep twin (3,blank) = some (1,moved) ∧ sourceStep twin (1,moved) = none ∧
    Reaches (tmStep u15) (compile twin 0 (0,blank)) y ∧
    Reaches (tmStep u15) (compile twin 0 (3,blank)) y ∧ tmStep u15 y = none := by
  obtain ⟨y,hy,stop⟩ := halt_machine alphabet (controls 4) (program twin) 1940 rest
  have a := walk_reaches twin 15 (0,nwEncoding 0 blank)
  have b := walk_reaches twin 15 (0,nwEncoding 3 blank)
  rw [walk_zero] at a
  rw [walk_three] at b
  exact ⟨y,rfl,rfl,rfl,rfl,reaches_trans a hy,reaches_trans b hy,stop⟩


/-! ### The halting configuration, explicitly -/

/-- The right half of the interpreter's tape when it stops, nearest cell
first, without trailing blanks: the marked program and garbage, a
separator, and the remaining queue. -/
def core (prog : List Bool) (g k : Nat) (d : List Bool) : List Bool :=
  true::true::false::(markPairs (prog++List.replicate g false++List.replicate k false++[false])
    ++[true,true]++tokens (d++[false]))

theorem terminal_block' (ks : List Nat) (l d r : List Bool) :
    Reaches uStep
      (0,F (l++[true,true,false,false]++virgin (cells ks)++[true]) false
        (virgin (List.replicate ks.length true)++[true,true]++tokens d++[false,false,false]++r))
      (9,⟨l.reverse,true,true::true::false::
        (markPairs (cells ks++List.replicate ks.length false++[false])++[true,true]++
          tokens (d++[false])++false::r)⟩) := by
  let p := l++[true,true,false,false]
  let m := cells ks++List.replicate ks.length false
  have h1 := index_all ks p [] ([true,true]++tokens d++[false,false,false]++r)
  have h2 := bootstrap p m d r
  let tail' := markPairs (m++[false])++[true,true]++tokens (d++[false])++false::r
  have h3 : Reaches uStep (6,leftFocus (false::false::true::true::l.reverse) tail')
      (9,⟨l.reverse,true,true::true::false::tail'⟩) :=
    .next rfl (.next rfl (.next rfl (.refl _)))
  have hh : L p tail' = leftFocus (false::false::true::true::l.reverse) tail' := by simp [p,L]
  rw [←hh] at h3
  simp [tail',p,m,List.append_assoc,markPairs,List.flatMap_append,tokens] at h1 h2 h3 ⊢
  exact reaches_trans h1 (reaches_trans h2 h3)

theorem terminal' (progs : List (List Bool)) (hf : ∀ op ∈ progs, U15Layout.fits op)
    (d : List Bool) (g : Nat) :
    Reaches (tmStep u15)
      (canonical (code progs) g (List.replicate (10*progs.length+3) false++[true,true]++d))
      ⟨9,true,0,bits (core (code progs) g (10*progs.length+3) d)⟩ := by
  obtain ⟨ks,hks,hn⟩ := assigned progs g hf
  have hr := terminal_block' ks [] d []
  have hh := project_reaches hr
  have hdrop := drop_pad (virgin (List.replicate ks.length true)++[true,true]++tokens d)
    [false,false,false] (by decide)
  have htok : tokens (List.replicate ks.length false++[true,true]++d) =
      virgin (List.replicate ks.length true)++[true,true]++tokens d := by
    change (List.flatMap token _) = _
    simp only [List.flatMap_append,←tokens_cb,tokens]; rfl
  have hend := drop_pad (core (cells ks) 0 ks.length d) [false] (by decide)
  rw [←hn]
  simp only [projectU,F,List.nil_append,List.append_assoc,List.cons_append] at hh
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hdrop
  rw [hdrop] at hh
  simp only [List.append_assoc,List.cons_append,List.nil_append] at htok
  simp only [core,List.replicate_zero,List.append_nil,List.append_assoc,List.cons_append,
    List.nil_append] at hend
  have hz : bits ([] : List Bool) = 0 := rfl
  simp only [List.reverse_nil] at hh
  rw [hend,hz] at hh
  simpa only [canonical,projectU,F,haltCode,htok,hks,core,List.append_assoc,List.cons_append,
    List.nil_append] using hh


/-- The symbols left in the queue when the source machine stops on `t`:
the right side, a boundary, the reversed left side, and the head marker. -/
def queue (t : Tape) : List C := (around t).map C.data++[C.mark]

/-- The configuration in which the interpreter stops. Only the garbage
count `g` depends on the history. -/
def haltAt (M : Machine (Fin n)) (g : Nat) (t : Tape) : Config State :=
  ⟨9,true,0,bits (core (code (entries alphabet (controls n) (program M))) g
    (10*(alphabet.length*((controls n).length+1))+3)
    (frames alphabet (controls n) ((queue t).map .inl)))⟩

theorem halt_explicit (M : Machine (Fin n)) (g : Nat) (t : Tape) :
    Reaches (tmStep u15)
      (state alphabet (controls n) (program M) g (.inr none :: (queue t).map .inl))
      (haltAt M g t) := by
  have hr := terminal' (entries alphabet (controls n) (program M))
    (all_fit alphabet (controls n) (program M))
    (frames alphabet (controls n) ((queue t).map .inl)) g
  have e : frames alphabet (controls n) (.inr none :: (queue t).map .inl) =
      List.replicate (10*(entries alphabet (controls n) (program M)).length+3) false++
        [true,true]++frames alphabet (controls n) ((queue t).map .inl) := by
    rw [entries_length]
    rfl
  unfold state haltAt
  rw [e,←entries_length alphabet (controls n) (program M)]
  exact hr

theorem halt_word (M : Machine (Fin n)) (i : Fin n) (t : Tape) (h : M i t.head = none) :
    Reaches (biStep (totalProgram (program M))) (nwEncoding i t)
      (.inr none :: (queue t).map .inl) := by
  have hs : biStep (totalProgram (program M)) (nwEncoding i t) =
      some ((queue t).map Sum.inl++[.inr none]) := by
    rw [nwEncoding_form]
    simp [queue,biStep,totalProgram,program,h,List.map_append,Write.word,List.append_assoc,
      List.map_map,Function.comp_def]
  have hr := rotate (totalProgram (program M)) (queue t) [.inr none] []
  exact .next hs (by simpa using hr)

theorem reach_checkpoint (M : Machine (Fin n)) {z u : Fin n × Tape}
    (h : Reaches (sourceStep M) z u) (g : Nat) :
    ∃ g', Reaches (tmStep u15) (compile M g z) (compile M g' u) := by
  induction h generalizing g with
  | refl => exact ⟨g,.refl _⟩
  | next hs _ ih =>
    obtain ⟨g1,y,hy,hr⟩ := sim M g hs
    obtain ⟨g2,h2⟩ := ih g1
    exact ⟨g2,.next hy (reaches_trans hr h2)⟩

/-- **The halting configuration.** If the source machine reaches `u` and
stops there, the interpreter stops in `haltAt M g u.2` for some `g`. -/
theorem halt_form (M : Machine (Fin n)) {z u : Fin n × Tape}
    (h : Reaches (sourceStep M) z u) (stop : sourceStep M u = none) :
    ∃ g, Reaches (tmStep u15) (compile M 0 z) (haltAt M g u.2) := by
  obtain ⟨g1,h1⟩ := reach_checkpoint M h 0
  rcases u with ⟨i,t⟩
  have hm : M i t.head = none := by
    cases hm : M i t.head with
    | none => rfl
    | some w => simp [sourceStep,hm] at stop
  obtain ⟨g2,h2⟩ := many_steps alphabet (controls n) (by decide) alphabet_mem controls_mem _
    (halt_word M i t hm) g1
  exact ⟨g2,reaches_trans h1 (reaches_trans h2 (halt_explicit M g2 t))⟩

theorem halt_stops (M : Machine (Fin n)) (g : Nat) (t : Tape) :
    tmStep u15 (haltAt M g t) = none := rfl

/-! ### Reading the tape back -/

def digits : Nat → Nat → List Bool
  | 0,_ => []
  | k+1,a => lowbit a :: digits k (a/2)

theorem word_right (k a b : Nat) : (word k a b).map Prod.snd = digits k b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp [word,digits,ih]

theorem digits_zero (k : Nat) : digits k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [digits,ih,lowbit,List.replicate_succ]

theorem digits_bits (R : List Bool) (k : Nat) (h : R.length ≤ k) :
    digits k (bits R) = R++List.replicate (k-R.length) false := by
  induction R generalizing k with
  | nil => simpa [bits] using digits_zero k
  | cons x R ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have half : (2*bits R+x.toNat)/2 = bits R := by cases x <;> simp <;> omega
      simp only [digits,bits,low,half,List.length_cons,Nat.add_sub_add_right,List.cons_append]
      rw [ih k (by simpa using h)]

theorem bits_last (R : List Bool) : 2^R.length ≤ bits (R++[true]) := by
  induction R with
  | nil => decide
  | cons x R ih =>
    simp only [List.cons_append,bits,List.length_cons,Nat.pow_succ]
    omega

def dropMarked : List Bool → List Bool
  | true :: _ :: r => dropMarked r
  | l => l

def untoken : List Bool → List Bool
  | false :: true :: r => false :: untoken r
  | true :: r => true :: untoken r
  | _ => []

def unframe : Nat → List Bool → List Nat
  | k,false :: r => unframe (k+1) r
  | k,true :: true :: r => k :: unframe 0 r
  | _,_ => []

def symbol (k : Nat) : C :=
  if k < 10 then .mark else if k < 20 then .data (.bit false)
  else if k < 30 then .data (.bit true) else .data .boundary

def bitsOf : List C → List Bool
  | .data (.bit b) :: r => b :: bitsOf r
  | _ => []

def pastBoundary : List C → List C
  | [] => []
  | .data .boundary :: r => r
  | _ :: r => pastBoundary r

/-- The symbols of the queue, read from the right half of the tape. -/
def readQueue (R : List Bool) : List C :=
  (unframe 0 (untoken (dropMarked (R.drop 3)))).map symbol

/-- The source tape on the right of the head and on its left, nearest cell first. -/
def readTape (R : List Bool) : List Bool × List Bool :=
  (bitsOf (readQueue R),(bitsOf (pastBoundary (readQueue R))).reverse)

theorem drop_marked (m X : List Bool) : dropMarked (markPairs m++X) = dropMarked X := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    change dropMarked (true :: b :: (markPairs m++X)) = _
    rw [dropMarked,ih]

theorem drop_false (X : List Bool) : dropMarked (false :: X) = false :: X := rfl

theorem frames_head (es : List (Q (Fin n))) (a : C) (w : Word n) :
    frames alphabet es (.inl a :: w) = false :: (rotOp alphabet es a++frames alphabet es w) := by
  simp only [frames,List.flatMap_cons,firstA,List.cons_append]

theorem untoken_tokens (d : List Bool) (k : Nat) :
    untoken (tokens d++List.replicate k false) = d := by
  induction d with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl
  | cons x d ih =>
    cases x
    · change untoken (false :: true :: (tokens d++List.replicate k false)) = _
      rw [untoken,ih]
    · change untoken (true :: (tokens d++List.replicate k false)) = _
      rw [untoken,ih]

theorem unframe_zeros (j k : Nat) (X : List Bool) :
    unframe k (List.replicate j false++X) = unframe (k+j) X := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,unframe,ih]
    congr 1; omega

theorem unframe_queue (es : List (Q (Fin n))) (q : List C) :
    unframe 0 (frames alphabet es (q.map .inl)++[false]) = q.map (nA alphabet) := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [List.map_cons,frames,List.flatMap_cons,U15BiTag.frame,List.append_assoc] at ih ⊢
    rw [unframe_zeros,Nat.zero_add]
    change unframe (nA alphabet a) (true :: true :: _) = _
    rw [unframe]
    exact congrArg _ ih

theorem symbol_code (a : C) : symbol (nA alphabet a) = a := by
  cases a with
  | mark => decide
  | data a => cases a with
    | boundary => decide
    | bit b => cases b <;> decide

theorem bits_of (bs : List Bool) (x : C) (X : List C) (h : ∀ b, x ≠ .data (.bit b)) :
    bitsOf (bs.map (fun b => C.data (.bit b))++x :: X) = bs := by
  induction bs with
  | nil =>
    cases x with
    | mark => rfl
    | data a => cases a with
      | boundary => rfl
      | bit b => exact absurd rfl (h b)
  | cons b bs ih => simp [bitsOf,ih]

theorem past_boundary (bs : List Bool) (X : List C) :
    pastBoundary (bs.map (fun b => C.data (.bit b))++C.data .boundary :: X) = X := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pastBoundary,ih]

theorem read_queue (t : Tape) :
    bitsOf (queue t) = t.right ∧ (bitsOf (pastBoundary (queue t))).reverse = t.left := by
  have shape : queue t = t.right.map (fun b => C.data (.bit b))++C.data .boundary ::
      (t.left.reverse.map (fun b => C.data (.bit b))++C.mark :: []) := by
    simp [queue,around,List.map_append,List.map_map,Function.comp_def]
  rw [shape,bits_of _ _ _ (by intro b h; cases h),past_boundary,
    bits_of _ _ _ (by intro b h; cases h),List.reverse_reverse]
  exact ⟨rfl,rfl⟩

/-- **Reading the halting tape.** Trailing blanks do not matter. -/
theorem read_core (es : List (Q (Fin n))) (prog : List Bool) (g k j : Nat) (t : Tape) :
    readTape (core prog g k (frames alphabet es ((queue t).map .inl))++List.replicate j false) =
      (t.right,t.left) := by
  have first : ∃ d, tokens (frames alphabet es ((queue t).map .inl)++[false]) = false :: d := by
    cases hq : queue t with
    | nil => simp [queue] at hq
    | cons a q =>
      rw [List.map_cons,frames_head,List.cons_append]
      exact ⟨_,rfl⟩
  obtain ⟨d,hd⟩ := first
  have q : readQueue (core prog g k (frames alphabet es ((queue t).map .inl))++
      List.replicate j false) = queue t := by
    unfold readQueue core
    simp only [List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_assoc]
    rw [drop_marked]
    change (unframe 0 (untoken (dropMarked (tokens _++List.replicate j false)))).map symbol = _
    rw [hd,List.cons_append,drop_false,←List.cons_append,←hd,untoken_tokens,unframe_queue,
      List.map_map]
    simp [Function.comp_def,symbol_code]
  unfold readTape
  rw [q]
  exact Prod.ext (read_queue t).1 (read_queue t).2


/-! ### The halting frame -/

theorem frame_reaches {c y : Config State} (h : Reaches (tmStep u15) c y)
    (stop : tmStep u15 y = none) (N : Nat) (ok : fits N c) :
    ∃ k, StopsIn (tmStep u15) k c ∧ frame (encode N c) k = encode (N+2*k) y ∧
      fits (N+2*k) y := by
  induction h generalizing N with
  | refl => exact ⟨0,.stop stop,rfl,ok⟩
  | next hs _ ih =>
    obtain ⟨k,hk,fr,fit⟩ := ih stop (N+2) (bound N _ ok hs)
    refine ⟨k+1,.more hs hk,?_,?_⟩
    · rw [frame,after,next N _ ok,hs]
      simp only [Option.map_some,Option.getD_some]
      rw [fr]
      congr 1; omega
    · rw [show N+2*(k+1) = N+2+2*k by omega]
      exact fit

theorem stop_once {X : Type} {f : X → Option X} {x : X} {i j : Nat}
    (a : StopsIn f i x) (b : StopsIn f j x) : i = j := by
  induction a generalizing j with
  | stop h =>
    cases b with
    | stop => rfl
    | more e _ => simp [h] at e
  | more h _ ih =>
    cases b with
    | stop e => simp [h] at e
    | more e rest =>
      rw [h] at e
      cases e
      rw [ih rest]

theorem core_last (prog : List Bool) (g k : Nat) (d : List Bool) :
    ∃ X, core prog g k d = X++[true] :=
  ⟨true::true::false::(markPairs (prog++List.replicate g false++List.replicate k false++[false])
    ++[true,true]++tokens d++[false]),by
    simp [core,tokens,token,List.flatMap_append,List.append_assoc]⟩

/-- **The source tape at the halt.** Suppose the source machine, started
in `z`, reaches `u` and stops there. Then the row of the interpreter's
halting frame gives the tape of `u` on both sides of the head. -/
theorem tape_at_halt (M : Machine (Fin n)) (z u : Fin n × Tape) (k : Nat)
    (reach : Reaches (sourceStep M) z u) (stop : sourceStep M u = none)
    (stops : StopsIn (tmStep u15) k (compile M 0 z)) :
    readTape ((frame (input M z) k).row.map Prod.snd) = (u.2.right,u.2.left) := by
  obtain ⟨g,hg⟩ := halt_form M reach stop
  obtain ⟨j,hj,fr,fit⟩ := frame_reaches hg (halt_stops M g u.2) (width (compile M 0 z))
    (enough _)
  have e : j = k := stop_once hj stops
  subst e
  have lt : bits (core (code (entries alphabet (controls n) (program M))) g
      (10*(alphabet.length*((controls n).length+1))+3)
      (frames alphabet (controls n) ((queue u.2).map .inl))) <
        2^(width (compile M 0 z)+2*j) := fit.2
  obtain ⟨X,hX⟩ := core_last (code (entries alphabet (controls n) (program M))) g
    (10*(alphabet.length*((controls n).length+1))+3)
    (frames alphabet (controls n) ((queue u.2).map .inl))
  have len : (core (code (entries alphabet (controls n) (program M))) g
      (10*(alphabet.length*((controls n).length+1))+3)
      (frames alphabet (controls n) ((queue u.2).map .inl))).length ≤
        width (compile M 0 z)+2*j := by
    rw [hX] at lt ⊢
    have low := bits_last X
    rw [List.length_append,List.length_singleton]
    apply Classical.byContradiction
    intro bad
    have := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show width (compile M 0 z)+2*j ≤ X.length by omega)
    omega
  change readTape ((frame (encode (width (compile M 0 z)) (compile M 0 z)) j).row.map Prod.snd) = _
  rw [fr]
  change readTape ((word _ _ (bits (core _ _ _ _))).map Prod.snd) = _
  rw [word_right,digits_bits _ _ len,read_core]

#print axioms lost
#print axioms halt_form
#print axioms read_core
#print axioms tape_at_halt
end Stream15.Value
