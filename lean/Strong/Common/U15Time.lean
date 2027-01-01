import Rule54Lean.U15Universal

/-! How many moves U15 makes for one step of the compiled bi-tag system.
The pinned proofs show that each phase ends. Here the same phases are
followed with a count: every scanner moves the head once per cell, so each
count is a length of a word on the tape. -/
namespace Stream15.Moves
open Rule54Lean Tag SourceMachine Kleene NW U15Scans U15Index U15Print
open U15Interpreter U15Layout

/-- A run of exactly `n` steps. -/
inductive Steps {X : Type} (f : X → Option X) : Nat → X → X → Prop
  | refl (a) : Steps f 0 a a
  | next {n a b c} : f a = some b → Steps f n b c → Steps f (n+1) a c

variable {X : Type} {f : X → Option X}

theorem Steps.trans {m n : Nat} {a b c : X} (h : Steps f m a b) (g : Steps f n b c) :
    Steps f (m+n) a c := by
  induction h with
  | refl => rwa [Nat.zero_add]
  | @next m a b d s _ ih => rw [show m+1+n = m+n+1 by omega]; exact .next s (ih g)

theorem Steps.reaches {n : Nat} {a b : X} (h : Steps f n a b) : Reaches f a b := by
  induction h with
  | refl => exact .refl _
  | next s _ ih => exact .next s ih

theorem Steps.stops {n k : Nat} {a b : X} (h : Steps f n a b) (s : StopsIn f k b) :
    StopsIn f (n+k) a := by
  induction h with
  | refl => rwa [Nat.zero_add]
  | @next m a b d e _ ih => rw [show m+1+k = m+k+1 by omega]; exact .more e (ih s)

/-- A run of at most `B` steps. -/
def Within (f : X → Option X) (B : Nat) (a b : X) := ∃ n, n ≤ B ∧ Steps f n a b

theorem Within.trans {B C : Nat} {a b c : X} (h : Within f B a b) (g : Within f C b c) :
    Within f (B+C) a c := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨n,hn,g⟩ := g
  exact ⟨m+n,by omega,h.trans g⟩

theorem Within.le {B C : Nat} {a b : X} (h : Within f B a b) (le : B ≤ C) : Within f C a b := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,by omega,h⟩

/-! ### The scanners -/

private theorem left_one (s : State) (hs : s=3 ∨ s=6) (l r : List Bool) (b : Bool) :
    Steps uStep 2 (s,L (l++[true,b]) r) (s,L l (true::b::r)) := by
  rcases hs with rfl|rfl <;> cases b <;>
    simp only [L,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append] <;> exact .next rfl (.next rfl (.refl _))

theorem leftMarked (s : State) (hs : s=3 ∨ s=6) (xs l r : List Bool) :
    ∃ n, n = 2*xs.length ∧ Steps uStep n (s,L (l ++ markPairs xs) r) (s,L l (markPairs xs ++ r)) := by
  induction xs generalizing l r with
  | nil => exact ⟨0,rfl,by simpa [markPairs] using Steps.refl (f:=uStep) (s,L l r)⟩
  | cons x xs ih =>
    obtain ⟨n,hn,h1⟩ := ih (l++[true,x]) r
    have h2 := left_one s hs l (markPairs xs++r) x
    exact ⟨n+2,by rw [List.length_cons]; omega,
      by simpa [markPairs,List.append_assoc] using h1.trans h2⟩

private theorem leftZero (l r : List Bool) :
    Steps uStep 2 (3,L (l++[false,false]) r) (3,L l (true::false::r)) := by
  simp only [L,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append]
  exact .next rfl (.next rfl (.refl _))

theorem leftZeros (k : Nat) (l r : List Bool) :
    ∃ n, n = 2*k ∧ Steps uStep n (3,L (l ++ zeroPairs k) r)
      (3,L l (markPairs (List.replicate k false)++r)) := by
  induction k generalizing l r with
  | zero => exact ⟨0,rfl,by simpa [zeroPairs,markPairs] using Steps.refl (f:=uStep) (3,L l r)⟩
  | succ k ih =>
    obtain ⟨n,hn,h1⟩ := ih (l++[false,false]) r
    have h2 := leftZero l (markPairs (List.replicate k false)++r)
    exact ⟨n+2,by omega,by
      simpa [zeroPairs,markPairs,List.replicate_succ,List.append_assoc] using h1.trans h2⟩

theorem rightMarkedNext (s : State) (hs : s=0 ∨ s=11) (xs l r : List Bool) (x y : Bool) :
    ∃ n, n = 2*xs.length+2 ∧ Steps uStep n (s,F l x (markPairs xs ++ true::y::r))
      (s,F (l ++ (x :: markPairs xs) ++ [true]) y r) := by
  induction xs generalizing l x with
  | nil =>
    refine ⟨2,rfl,?_⟩
    rcases hs with rfl|rfl <;> cases x <;>
      simp [F,markPairs] <;> exact .next rfl (.next rfl (.refl _))
  | cons h xs ih =>
    have hp : Steps uStep 2 (s,F l x (true::h::(markPairs xs++true::y::r)))
        (s,F (l++[x,true]) h (markPairs xs++true::y::r)) := by
      rcases hs with rfl|rfl <;> cases x <;> simp [F] <;> exact .next rfl (.next rfl (.refl _))
    obtain ⟨n,hn,hq⟩ := ih (l++[x,true]) h
    exact ⟨2+n,by rw [List.length_cons]; omega,by
      simpa [markPairs,List.append_assoc] using hp.trans hq⟩

private theorem indexLeftTurn (l r : List Bool) :
    Steps uStep 2 (3,⟨false::l,true,r⟩) (0,⟨true::l,true,r⟩) :=
  .next rfl (.next rfl (.refl _))

private theorem indexRightTurn (l r : List Bool) :
    Steps uStep 4 (0,⟨l,false,false::true::r⟩) (3,⟨l,false,true::false::r⟩) :=
  .next rfl (.next rfl (.next rfl (.next rfl (.refl _))))

/-- One index operation with its count. -/
theorem indexRound (l : List Bool) (k : Nat) (suffix r : List Bool) :
    let left := l ++ [false,true] ++ zeroPairs k ++ markPairs suffix ++ [true]
    let after := l ++ [true,true] ++ markPairs (List.replicate k false ++ suffix ++ [false]) ++ [true]
    ∃ n, n = 4*k+4*suffix.length+12 ∧
      Steps uStep n (0,F left false (false::true::r)) (0,F after false r) := by
  dsimp only
  let p := l ++ [false,true]
  let a := p ++ zeroPairs k
  let old := a ++ markPairs suffix ++ [true]
  let rest := true::false::r
  have h1 := indexRightTurn old.reverse r
  obtain ⟨n2,e2,h2⟩ := leftMarked 3 (.inl rfl) (suffix++[false]) a rest
  obtain ⟨n3,e3,h3⟩ := leftZeros k p (markPairs (suffix++[false])++rest)
  have h4 := indexLeftTurn l.reverse (markPairs (List.replicate k false)++markPairs (suffix++[false])++rest)
  obtain ⟨n5,e5,h5⟩ := rightMarkedNext 0 (.inl rfl) (List.replicate k false++suffix++[false]) (l++[true]) r true false
  have s2 : L (a++markPairs (suffix++[false])) rest =
      ⟨old.reverse,false,rest⟩ := by
    simp [L,leftFocus,old,markPairs,List.flatMap_append,List.reverse_append]
  have s4 (rr : List Bool) : L p rr = ⟨false::l.reverse,true,rr⟩ := by simp [L,leftFocus,p]
  rw [s2] at h2
  rw [s4] at h3
  have h12 := h1.trans h2
  have h123 := h12.trans h3
  have h1234 := h123.trans (by simpa [markPairs,List.flatMap_append,List.append_assoc] using h4)
  have hs5 : Steps uStep n5
      (0,⟨true::l.reverse,true,(markPairs (List.replicate k false)++markPairs (suffix++[false])++rest)⟩)
      (0,F (l++[true,true]++markPairs (List.replicate k false++suffix++[false])++[true]) false r) := by
    simpa [F,markPairs,List.flatMap_append,List.append_assoc,rest] using h5
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil] at e2 e5
  simp [markPairs,List.flatMap_append,List.append_assoc] at hs5
  refine ⟨4+n2+n3+2+n5,by omega,?_⟩
  simpa [F,old,a,p,rest,List.append_assoc,markPairs,List.flatMap_append] using h1234.trans hs5

private theorem virgin0 (n : Nat) : virgin (List.replicate n false) = zeroPairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [virgin,zeroPairs,List.replicate_succ] using congrArg (fun xs => false::false::xs) ih

theorem cells_length (k : Nat) (ks : List Nat) :
    (cells (k::ks)).length = (cells ks).length+k+1 := by
  simp [cells]; omega

/-- The whole index phase. The marked word has the same final length in every
round, which bounds each round. -/
theorem index_all (ks : List Nat) (l suffix r : List Bool) :
    ∃ n, n ≤ ks.length*(4*((cells ks).length+suffix.length+ks.length)+12) ∧
    Steps uStep n
      (0,F (l ++ virgin (cells ks) ++ markPairs suffix ++ [true]) false
        (virgin (List.replicate ks.length true)++r))
      (0,F (l ++ markPairs (cells ks ++ suffix ++ List.replicate ks.length false) ++ [true]) false r) := by
  induction ks generalizing suffix with
  | nil => exact ⟨0,Nat.zero_le _,by simp [cells,virgin,markPairs,Steps.refl]⟩
  | cons k ks ih =>
    let suf := true :: (List.replicate k false ++ suffix ++ [false])
    obtain ⟨n1,e1,h1⟩ := indexRound (l ++ virgin (cells ks)) k suffix (virgin (List.replicate ks.length true)++r)
    obtain ⟨n2,e2,h2⟩ := ih suf
    have len : suf.length = k+suffix.length+2 := by simp [suf]; omega
    simp [suf,markPairs,List.flatMap_append,List.append_assoc] at h1 h2
    have h := h1.trans h2
    have z := virgin0 k
    simp [virgin] at z
    refine ⟨n1+n2,?_,?_⟩
    · rw [len,show (cells ks).length+(k+suffix.length+2)+ks.length =
        (cells (k::ks)).length+suffix.length+(k::ks).length by
          rw [cells_length,List.length_cons]; omega] at e2
      have c := cells_length k ks
      rw [List.length_cons,Nat.succ_mul]
      rw [List.length_cons] at e2
      omega
    · simpa [cells,virgin,markPairs,List.flatMap_append,List.replicate_succ,
        List.append_assoc,z] using h

theorem token_length (d : List Bool) : (tokens d).length ≤ 2*d.length := by
  induction d with
  | nil => exact Nat.le_refl _
  | cons b d ih =>
    have t : (token b).length ≤ 2 := by cases b <;> decide
    have e : tokens (b::d) = token b ++ tokens d := rfl
    rw [e,List.length_append,List.length_cons]
    omega

theorem rightTokens (s : State) (hs : s=0 ∨ s=11) (d l r : List Bool) :
    ∃ n, n ≤ 2*d.length ∧ Steps uStep n (s,R l (tokens d ++ r)) (s,R (l ++ tokens d) r) := by
  induction d generalizing l with
  | nil => exact ⟨0,Nat.zero_le _,by simpa [tokens] using Steps.refl (f:=uStep) (s,R l r)⟩
  | cons b ds ih =>
    have h1 : ∃ n, n ≤ 2 ∧ Steps uStep n (s,R l (token b++(tokens ds++r)))
        (s,R (l++token b) (tokens ds++r)) := by
      rcases hs with rfl|rfl <;> cases b <;> simp only [R,token,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.cons_append]
      · exact ⟨2,by decide,.next rfl (.next rfl (.refl _))⟩
      · exact ⟨1,by decide,.next rfl (.refl _)⟩
      · exact ⟨2,by decide,.next rfl (.next rfl (.refl _))⟩
      · exact ⟨1,by decide,.next rfl (.refl _)⟩
    obtain ⟨n1,e1,h1⟩ := h1
    obtain ⟨n2,e2,h2⟩ := ih (l++token b)
    exact ⟨n1+n2,by rw [List.length_cons]; omega,by
      simpa [tokens,List.append_assoc] using h1.trans h2⟩

theorem leftTokens (s : State) (hs : s=6 ∨ s=7) (d l r : List Bool) :
    ∃ j, (j=6 ∨ j=7) ∧ ∃ n, n ≤ 2*d.length ∧
      Steps uStep n (s,L (l ++ tokens d) r) (j,L l (tokens d++r)) := by
  induction d generalizing l with
  | nil => exact ⟨s,hs,0,Nat.zero_le _,by simp [tokens,Steps.refl]⟩
  | cons b ds ih =>
    obtain ⟨j,hj,n,hn,hr⟩ := ih (l++token b)
    have h2 : ∃ n, n ≤ 2 ∧ Steps uStep n (j,L (l++token b) (tokens ds++r))
        ((if b then 6 else 7),L l (token b++(tokens ds++r))) := by
      rcases hj with rfl|rfl <;> cases b <;> simp only [L,token,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.cons_append,Bool.false_eq_true,ite_false,ite_true]
      · exact ⟨2,by decide,.next rfl (.next rfl (.refl _))⟩
      · exact ⟨1,by decide,.next rfl (.refl _)⟩
      · exact ⟨2,by decide,.next rfl (.next rfl (.refl _))⟩
      · exact ⟨1,by decide,.next rfl (.refl _)⟩
    obtain ⟨m,hm,h2⟩ := h2
    exact ⟨if b then 6 else 7,by cases b <;> simp,n+m,by rw [List.length_cons]; omega,by
      simpa [tokens,List.append_assoc] using hr.trans h2⟩

theorem leftDataBoundary (d l r : List Bool) :
    ∃ n, n ≤ 2*d.length+2 ∧
      Steps uStep n (6,L (l++[true,true]++tokens d) r) (6,L l (true::true::(tokens d++r))) := by
  obtain ⟨j,hj,n,hn,hr⟩ := leftTokens 6 (.inl rfl) d (l++[true,true]) r
  have h2 : Steps uStep 2 (j,L (l++[true,true]) (tokens d++r))
      (6,L l (true::true::(tokens d++r))) := by
    rcases hj with rfl|rfl <;> simp only [L,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append] <;> exact .next rfl (.next rfl (.refl _))
  exact ⟨n+2,by omega,hr.trans h2⟩

theorem bridge (s : State) (hs : s=0 ∨ s=11) (l r : List Bool) (x : Bool) :
    Steps uStep 3 (s,F l x (true::true::r)) (s,R (l++[x,true,true]) r) := by
  rcases hs with rfl|rfl <;> cases x <;> simp [F,R] <;>
    exact .next rfl (.next rfl (.next rfl (.refl _)))

theorem rightDataBoundary (s : State) (hs : s=0 ∨ s=11) (m l r : List Bool) :
    ∃ n, n ≤ 2*m.length+2 ∧ Steps uStep n (s,R l (markPairs m ++ true::true::r))
      (s,R (l++markPairs m++[true,true]) r) := by
  cases m with
  | nil =>
    refine ⟨2,Nat.le_refl _,?_⟩
    rcases hs with rfl|rfl <;> simp [markPairs,R] <;> exact .next rfl (.next rfl (.refl _))
  | cons x xs =>
    have h1 : Steps uStep 1 (s,R l (markPairs (x::xs)++true::true::r))
        (s,F (l++[true]) x (markPairs xs++true::true::r)) := by
      rcases hs with rfl|rfl <;> simp [markPairs,R,F] <;> exact .next rfl (.refl _)
    obtain ⟨n,hn,h2⟩ := rightMarkedNext s hs xs (l++[true]) r x true
    have h3 : Steps uStep 1 (s,F ((l++[true])++(x::markPairs xs)++[true]) true r)
        (s,R (l++markPairs (x::xs)++[true,true]) r) := by
      rcases hs with rfl|rfl <;> simp [markPairs,R,F,List.append_assoc,List.reverse_append] <;>
        exact .next rfl (.refl _)
    exact ⟨1+(n+1),by rw [List.length_cons]; omega,h1.trans (h2.trans h3)⟩

theorem emit (b : Bool) (l r : List Bool) :
    ∃ n, n ≤ 4 ∧ Steps uStep n (printer b,R l (blankNeed b ++ false::r))
      (6,L (l++token b) (false::r)) := by
  cases b
  · refine ⟨3,by decide,?_⟩
    have h : Steps uStep 3 (0,⟨l.reverse,false,false::false::r⟩) (6,⟨false::l.reverse,true,false::r⟩) :=
      .next rfl (.next rfl (.next rfl (.refl _)))
    simpa [printer,R,L,blankNeed,token,place,leftFocus] using h
  · refine ⟨4,by decide,?_⟩
    have h : Steps uStep 4 (11,⟨l.reverse,false,false::r⟩) (6,⟨l.reverse,true,false::r⟩) :=
      .next rfl (.next rfl (.next rfl (.next rfl (.refl _))))
    simpa [printer,R,L,blankNeed,token,place,leftFocus] using h

/-- One printing round: the head crosses the marked region and the queue, and returns. -/
theorem print_round (b : Bool) (d l m r : List Bool) :
    ∃ n, n ≤ 4*m.length+4*d.length+12 ∧
    Steps uStep n (printer b,R l (markPairs m++[true,true]++tokens d++blankNeed b++false::r))
      (6,L l (markPairs m++[true,true]++tokens (d++[b])++false::r)) := by
  have hs : printer b = 0 ∨ printer b = 11 := by cases b <;> simp [printer]
  let a := l++markPairs m
  let z := a++[true,true]
  let trail := blankNeed b++false::r
  obtain ⟨n1,e1,h1⟩ := rightDataBoundary (printer b) hs m l (tokens d++trail)
  obtain ⟨n2,e2,h2⟩ := rightTokens (printer b) hs d z trail
  obtain ⟨n3,e3,h3⟩ := emit b (z++tokens d) r
  obtain ⟨n4,e4,h4⟩ := leftDataBoundary (d++[b]) a (false::r)
  obtain ⟨n5,e5,h5⟩ := leftMarked 6 (.inr rfl) m l (true::true::(tokens (d++[b])++false::r))
  simp only [List.length_append,List.length_cons,List.length_nil] at e4
  simp [a,z,trail,List.append_assoc,tokens,List.flatMap_append] at h1 h2 h3 h4 h5 ⊢
  exact ⟨n1+(n2+(n3+(n4+n5))),by omega,h1.trans (h2.trans (h3.trans (h4.trans h5)))⟩

theorem decodePrint (b : Bool) (l m d r : List Bool) :
    let pre := l++[false]
    let remaining := markPairs m++[true,true]++tokens d++blankNeed b++false::r
    ∃ n, n ≤ 4*m.length+4*d.length+25 ∧ Steps uStep n (6,L (pre++virgin (opcode b)) remaining)
      (6,L pre (markPairs (opcode b++m)++[true,true]++tokens (d++[b])++false::r)) := by
  dsimp only
  let rr := markPairs m++[true,true]++tokens d++blankNeed b++false::r
  have first : ∃ n, n ≤ 5 ∧ Steps uStep n
      (6,L ((l++[false])++virgin (opcode b)) (markPairs m++[true,true]++tokens d++blankNeed b++false::r))
      (printer b,R (l++[false]) (markPairs (opcode b++m)++[true,true]++tokens d++blankNeed b++false::r)) := by
    cases b
    · have h : Steps uStep 3 (6,leftFocus (false::false::false::l.reverse) rr)
          (0,⟨false::l.reverse,true,false::rr⟩) :=
        .next rfl (.next rfl (.next rfl (.refl _)))
      exact ⟨3,by decide,by
        simpa [R,L,place,leftFocus,virgin,opcode,markPairs,printer,List.flatMap_append,List.append_assoc,rr]
          using h⟩
    · have h : Steps uStep 5 (6,leftFocus (false::false::true::false::false::l.reverse) rr)
          (11,⟨false::l.reverse,true,true::true::false::rr⟩) :=
        .next rfl (.next rfl (.next rfl (.next rfl (.next rfl (.refl _)))))
      exact ⟨5,by decide,by
        simpa [R,L,place,leftFocus,virgin,opcode,markPairs,printer,List.flatMap_append,List.append_assoc,rr]
          using h⟩
  obtain ⟨n1,e1,h1⟩ := first
  obtain ⟨n2,e2,h2⟩ := print_round b d (l++[false]) (opcode b++m) r
  have ob : (opcode b).length ≤ 2 := by cases b <;> decide
  rw [List.length_append] at e2
  exact ⟨n1+n2,by omega,h1.trans h2⟩

theorem body_length (ops : List Bool) : (body ops).length ≤ 2*ops.length+2 := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have ob : (opcode b).length ≤ 2 := by cases b <;> decide
    rw [body,List.length_append,List.length_cons]
    omega

/-- The printing phase: one round per printed bit. -/
theorem print_all (ops l m d r : List Bool) :
    let pre := l++[true]
    ∃ n, n ≤ ops.length*(4*(m.length+(body ops).length)+4*(d.length+ops.length)+25)+5 ∧
    Steps uStep n (6,L (pre++virgin (body ops))
        (markPairs m++[true,true]++tokens d++freeSpace ops++false::r))
      (13,R pre (markPairs (body ops++m)++[true,true]++tokens (d++ops)++false::r)) := by
  dsimp only
  induction ops generalizing m d with
  | nil =>
    let rr := markPairs m++[true,true]++tokens d++false::r
    have h : Steps uStep 5 (6,leftFocus (false::false::true::false::true::l.reverse) rr)
        (13,⟨true::l.reverse,true,true::true::false::rr⟩) :=
      .next rfl (.next rfl (.next rfl (.next rfl (.next rfl (.refl _)))))
    refine ⟨5,by omega,?_⟩
    simpa [rr,R,L,place,leftFocus,body,virgin,markPairs,freeSpace,List.append_assoc] using h
  | cons b bs ih =>
    obtain ⟨pref,h⟩ := body_last bs
    obtain ⟨rr,hrr⟩ : ∃ rr, freeSpace bs++false::r = false::rr := by
      cases bs with
      | nil => exact ⟨r,rfl⟩
      | cons a z => cases a <;> exact ⟨_,rfl⟩
    obtain ⟨n1,e1,h1'⟩ := decodePrint b ((l++[true])++pref) m d rr
    obtain ⟨n2,e2,h2⟩ := ih (opcode b++m) (d++[b])
    refine ⟨n1+n2,?_,?_⟩
    · have lb : (body (b::bs)).length = (body bs).length+(opcode b).length := by
        rw [body,List.length_append]
      have same : 4*((opcode b++m).length+(body bs).length)+4*((d++[b]).length+bs.length)+25 =
          4*(m.length+(body (b::bs)).length)+4*(d.length+(b::bs).length)+25 := by
        rw [lb]
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      rw [same] at e2
      rw [List.length_cons,Nat.succ_mul]
      rw [List.length_cons] at e2
      omega
    · simp [h,List.append_assoc,markPairs,List.flatMap_append,tokens,hrr] at h2 h1'
      have h12 := h1'.trans h2
      simp only [virgin] at h
      simp only [freeSpace] at hrr
      simpa [body,freeSpace,virgin,List.flatMap_append,hrr,h,List.append_assoc,markPairs,tokens] using h12

theorem restore_all (bs l r : List Bool) :
    Steps uStep (2*bs.length) (13, place l (word14 bs ++ r)) (13,place (restored l bs) r) := by
  induction bs generalizing l with
  | nil => exact .refl _
  | cons b s ih =>
    rw [List.length_cons,show 2*(s.length+1) = 2*s.length+1+1 by omega]
    apply Steps.next (b:=(14,place (false::l) (b::(word14 s++r))))
    · rfl
    apply Steps.next (b:=(13,place (b::false::l) (word14 s++r)))
    · cases b <;> rfl
    · exact ih _

theorem restore (l m r : List Bool) :
    ∃ n, n = 2*m.length+5 ∧ Steps uStep n (13,R l (markPairs m++[true,true]++false::r))
      (0,F (l++virgin m++[true]) false (false::r)) := by
  have h1 := restore_all (m++[true]) l.reverse (false::r)
  rw [map_restore,rev_restore] at h1
  have h2 : Steps uStep 3 (13,place (true::false::(l++virgin m).reverse) (false::r))
      (0,place (true::(l++virgin m).reverse) (false::false::r)) :=
    .next rfl (.next rfl (.next rfl (.refl _)))
  have e : 2*(m++[true]).length = 2*m.length+2 := by
    rw [List.length_append]; exact Nat.mul_add 2 m.length 1
  generalize 2*(m++[true]).length = n at h1 e
  refine ⟨n+3,by omega,?_⟩
  simpa [R,F,place,markPairs,virgin,List.flatMap_append,List.reverse_append,List.append_assoc] using
    (show _ from h1.trans (by
      simpa [place,virgin,List.flatMap_append,List.reverse_append,List.append_assoc] using h2))

theorem bootstrap (p m d r : List Bool) :
    ∃ n, n ≤ 4*d.length+2*m.length+13 ∧ Steps uStep n
      (0,F (p++markPairs m++[true]) false ([true,true]++tokens d++[false,false,false]++r))
      (6,L p (markPairs (m++[false])++[true,true]++tokens (d++[false])++false::r)) := by
  let l := p++markPairs m++[true]
  let z := l++[false,true,true]
  let tail' := false::false::false::r
  have h1 := bridge 0 (.inl rfl) l (tokens d++tail') false
  obtain ⟨n2,e2,h2⟩ := rightTokens 0 (.inl rfl) d z tail'
  obtain ⟨n3,e3,h3⟩ := emit false (z++tokens d) r
  obtain ⟨n4,e4,h4⟩ := leftDataBoundary (d++[false]) (p++markPairs (m++[false])) (false::r)
  obtain ⟨n5,e5,h5⟩ := leftMarked 6 (.inr rfl) (m++[false]) p (true::true::(tokens (d++[false])++false::r))
  simp only [List.length_append,List.length_cons,List.length_nil] at e4 e5
  refine ⟨3+(n2+(n3+(n4+n5))),by omega,?_⟩
  simp [l,z,tail',List.append_assoc,tokens,List.flatMap_append,markPairs,printer,blankNeed,token] at h1 h2 h3 h4 h5 ⊢
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-! ### One selected block -/

/-- Moves for one lookup with `k` delimiters, `o` printed bits, `m` marked
cells and a queue of `d` bits. -/
def blockTime (k o m d : Nat) : Nat := (k+o+1)*(12*(m+d+o)+45)

theorem compiled_block (ks : List Nat) (l suffix d ops r : List Bool)
    (hd : ∃ z, tokens (d++(false::ops)) ++ false::r = false::z) :
    let p := l++[true]++virgin (body ops)
    let m := cells ks ++ suffix ++ List.replicate ks.length false
    ∃ n, n ≤ blockTime ks.length ops.length m.length d.length ∧ Steps uStep n
      (0,F (p++virgin (cells ks)++markPairs suffix++[true]) false
        (virgin (List.replicate ks.length true)++[true,true]++tokens d++
          [false,false]++freeSpace ops++false::r))
      (0,F (p++virgin m++[false,false,true]) false (tokens (d++(false::ops))++false::r)) := by
  dsimp only
  let p := l++[true]++virgin (body ops)
  let m := cells ks ++ suffix ++ List.replicate ks.length false
  let remaining := tokens d++[false,false]++freeSpace ops++false::r
  obtain ⟨n1,e1,hi⟩ := index_all ks p suffix ([true,true]++remaining)
  obtain ⟨rr,hrr⟩ := free_starts ops r
  obtain ⟨n2,e2,hb⟩ := bootstrap p m d rr
  obtain ⟨n3,e3,hp⟩ := print_all ops l (m++[false]) (d++[false]) r
  obtain ⟨tail',ht⟩ := hd
  obtain ⟨n4,e4,hr⟩ := restore (l++[true]) (body ops++m++[false]) tail'
  refine ⟨n1+n2+n3+n4,?_,?_⟩
  · have lm : m.length = (cells ks).length+suffix.length+ks.length := by
      simp only [m,List.length_append,List.length_replicate]
    have lb := body_length ops
    change _ ≤ blockTime ks.length ops.length m.length d.length
    rw [←lm] at e1
    simp only [List.length_append,List.length_cons,List.length_nil] at e3 e4
    generalize m.length = M at e1 e2 e3 e4 ⊢
    generalize (body ops).length = B at e3 e4 lb
    generalize ops.length = o at e3 e4 lb ⊢
    generalize ks.length = k at e1 ⊢
    generalize d.length = D at e2 e3 ⊢
    have a1 : k*(4*M+12) ≤ k*(12*(M+D+o)+45) := Nat.mul_le_mul_left _ (by omega)
    have a2 : o*(4*(M+(0+1)+B)+4*(D+(0+1)+o)+25) ≤ o*(12*(M+D+o)+41) :=
      Nat.mul_le_mul_left _ (by omega)
    have a3 : o*(12*(M+D+o)+45) = o*(12*(M+D+o)+41)+o*4 := by rw [←Nat.mul_add]
    unfold blockTime
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  simp [remaining,List.append_assoc,hrr] at hi
  simp [p,List.append_assoc] at hb
  simp [List.append_assoc,hrr] at hp
  simp [tokens,List.flatMap_append,List.append_assoc] at hp hb ht
  simp [markPairs,List.flatMap_append,List.append_assoc] at hp hb hr
  simp [p,m,markPairs,List.flatMap_append,List.append_assoc] at hi hb hp hr
  have h123 := (hi.trans hb).trans hp
  rw [ht] at h123
  have h1234 := h123.trans hr
  simp [List.append_assoc,virgin,List.flatMap_append,markPairs,tokens,hrr,ht] at h1234 ⊢
  exact h1234

/-- The terminal block, which ends at the one undefined transition. -/
theorem terminal_block (ks : List Nat) (l d r : List Bool) :
    ∃ n z, n ≤ blockTime ks.length 0 ((cells ks).length+ks.length) d.length ∧ Steps uStep n
      (0,F (l++[true,true,false,false]++virgin (cells ks)++[true]) false
        (virgin (List.replicate ks.length true)++[true,true]++tokens d++[false,false,false]++r))
      z ∧ uStep z = none := by
  let p := l++[true,true,false,false]
  let m := cells ks++List.replicate ks.length false
  obtain ⟨n1,e1,h1⟩ := index_all ks p [] ([true,true]++tokens d++[false,false,false]++r)
  obtain ⟨n2,e2,h2⟩ := bootstrap p m d r
  let tail' := markPairs (m++[false])++[true,true]++tokens (d++[false])++false::r
  have h3 : Steps uStep 3 (6,leftFocus (false::false::true::true::l.reverse) tail')
      (9,⟨l.reverse,true,true::true::false::tail'⟩) :=
    .next rfl (.next rfl (.next rfl (.refl _)))
  have hh : L p tail' = leftFocus (false::false::true::true::l.reverse) tail' := by simp [p,L]
  rw [←hh] at h3
  refine ⟨n1+(n2+3),(9,⟨l.reverse,true,true::true::false::tail'⟩),?_,?_,rfl⟩
  · have lm : m.length = (cells ks).length+ks.length := by
      simp only [m,List.length_append,List.length_replicate]
    rw [show (cells ks).length+([]:List Bool).length+ks.length = (cells ks).length+ks.length from rfl,
      ←lm] at e1
    rw [←lm]
    generalize m.length = M at e1 e2 ⊢
    generalize ks.length = k at e1 ⊢
    generalize d.length = D at e2 ⊢
    have a1 : k*(4*M+12) ≤ k*(12*(M+D+0)+45) := Nat.mul_le_mul_left _ (by omega)
    unfold blockTime
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.zero_mul]
    omega
  · simp [tail',p,m,List.append_assoc,markPairs,List.flatMap_append,tokens] at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

theorem project {n : Nat} {z y : Zipper} (h : Steps uStep n z y) :
    Steps (tmStep u15) n (projectU z) (projectU y) := by
  induction h with
  | refl => exact .refl _
  | @next n a b c h _ ih =>
    apply Steps.next (b:=projectU b) _ ih
    rw [←project_step,h]; rfl

theorem blockTime_mono {k o m d k' o' m' d' : Nat} (hk : k ≤ k') (ho : o ≤ o') (hm : m ≤ m')
    (hd : d ≤ d') : blockTime k o m d ≤ blockTime k' o' m' d' :=
  Nat.mul_le_mul (by omega) (by omega)

/-- One step of the interpreter's queue, in the normal form of the pinned
compiler. -/
theorem canonical_step (all : List Bool) (g : Nat) (ks : List Nat) (l d ops : List Bool)
    (hs : physical all g = (l++[true]++virgin (body ops))++virgin (cells ks))
    (hd : ∃ z, tokens (d++(false::ops))++[false]=false::z) :
    ∃ n, n ≤ blockTime ks.length ops.length (all.length+g+1+ks.length) d.length ∧
    Steps (tmStep u15) n
      (canonical all g (List.replicate ks.length false++[true,true]++d))
      (canonical all (g+ks.length+1) (d++false::ops)) := by
  let p := l++[true]++virgin (body ops)
  let A := virgin (List.replicate ks.length true)++[true,true]++tokens d
  obtain ⟨n,hn,h0⟩ := compiled_block ks l [] d ops [] hd
  have h := project h0
  refine ⟨n,Nat.le_trans hn (blockTime_mono (Nat.le_refl _) (Nat.le_refl _) ?_ (Nat.le_refl _)),?_⟩
  · have v (xs : List Bool) : (virgin xs).length = 2*xs.length := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [show virgin (x::xs) = false::x::virgin xs from rfl,List.length_cons,List.length_cons,ih,
          List.length_cons]
        omega
    have e := congrArg List.length hs
    simp only [physical,haltCode,List.length_append,v,List.length_replicate,List.length_cons,
      List.length_nil] at e ⊢
    omega
  have h1 : tokens (List.replicate ks.length false++[true,true]++d) = A := by
    unfold A
    rw [show ∀ a b, tokens (a++b) = tokens a ++ tokens b by simp [tokens,List.flatMap_append]]
    rw [show ∀ a b, tokens (a++b) = tokens a ++ tokens b by simp [tokens,List.flatMap_append]]
    rw [tokens_cb]
    simp [tokens,token,List.append_assoc]
  have h2 := drop_pad A _ (pad_empty ops)
  have h3 := bits_zeros (tokens (d++false::ops)) 1
  have hh := physical_add all g ks.length
  change Steps (tmStep u15) n
    ⟨0,false,bits ((physical all g++[true]).reverse),bits (tokens (List.replicate ks.length false++[true,true]++d))⟩
    ⟨0,false,bits ((physical all (g+ks.length+1)++[true]).reverse),bits (tokens (d++false::ops))⟩
  rw [hh,hs,h1]
  simp only [A,List.append_assoc,List.cons_append,List.nil_append] at h2 ⊢
  simp only [projectU,F,List.append_nil,List.nil_append,markPairs,List.flatMap_nil,virgin,
    List.flatMap_append,List.append_assoc,List.cons_append] at h
  simp only [virgin] at h2 ⊢
  rw [h2] at h
  simp only [List.replicate_one] at h3
  simpa only [h3] using h

theorem dispatch (low high : List (List Bool)) (ops d : List Bool) (g : Nat)
    (hl : ∀ x ∈ low, fits x) (hf : fits ops)
    (hd : ∃ z, tokens (d++(false::ops))++[false]=false::z) :
    let P := code (low++ops::high)
    let n := 10*low.length+3
    ∃ t, t ≤ blockTime n ops.length (P.length+g+1+n) d.length ∧
    Steps (tmStep u15) t
      (canonical P g (List.replicate n false++[true,true]++d))
      (canonical P (g+n+1) (d++false::ops)) := by
  dsimp only
  obtain ⟨ks,hks,hn⟩ := assigned low g hl
  obtain ⟨t,ht⟩ := block_pre hf
  apply (hn ▸ canonical_step (code (low++ops::high)) g ks (haltCode++virgin (table high)++t) d ops _ hd)
  unfold physical code at *
  rw [table_append, table, hks]
  simp only [virgin,List.flatMap_append,List.append_assoc] at ht ⊢
  rw [ht]
  simp only [List.append_assoc]

theorem terminal (progs : List (List Bool)) (hf : ∀ op ∈ progs, fits op)
    (d : List Bool) (g : Nat) :
    ∃ t z, t ≤ blockTime (10*progs.length+3) 0 ((code progs).length+g+(10*progs.length+3)) d.length ∧
      Steps (tmStep u15) t
        (canonical (code progs) g (List.replicate (10*progs.length+3) false++[true,true]++d)) z ∧
      tmStep u15 z = none := by
  obtain ⟨ks,hks,hn⟩ := assigned progs g hf
  obtain ⟨t,z,le,hr,stop⟩ := terminal_block ks [] d []
  refine ⟨t,projectU z,?_,?_,by rw [←project_step,stop]; rfl⟩
  · have e := congrArg List.length hks
    rw [List.length_append,List.length_replicate] at e
    rw [hn,e] at le
    exact le
  have hh := project hr
  have hdrop := drop_pad (virgin (List.replicate ks.length true)++[true,true]++tokens d) [false,false,false] (by decide)
  have htok : tokens (List.replicate ks.length false++[true,true]++d) =
      virgin (List.replicate ks.length true)++[true,true]++tokens d := by
    change (List.flatMap token _) = _
    simp only [List.flatMap_append,←tokens_cb,tokens]; rfl
  rw [←hn]
  simp only [projectU,F,List.nil_append,List.append_assoc,List.cons_append] at hh
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hdrop
  rw [hdrop] at hh
  simp only [List.append_assoc,List.cons_append,List.nil_append] at htok
  simpa only [canonical,projectU,F,haltCode,htok,hks,List.append_assoc,List.cons_append,List.nil_append] using hh

#print axioms dispatch
#print axioms terminal
end Stream15.Moves
