import NoLast

/-! Serial control for the shared clock and data port. One call to 'step'
    consumes one selected (already inverted) data reply, not a whole pair.
    The first true bit after arming fixes the triple boundary. After a
    false validity bit no further input can affect the current sweep. -/
namespace Stream15.Serial
open Rule54Lean Tag SourceMachine
open NoLast

def encode : List Letter → List Bool
  | [] => []
  | x :: xs => true :: x.1 :: x.2 :: encode xs

def bit (xs : List Letter) (k : Nat) := (encode xs).getD k false

theorem size (xs : List Letter) : (encode xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [encode,List.length_cons,ih]; omega

theorem field (xs : List Letter) (i j : Nat) (hi : i < xs.length) (hj : j < 3) :
    bit xs (3*i+j) =
      if j=0 then true else if j=1 then (xs.getD i zero).1 else (xs.getD i zero).2 := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl
    | succ i =>
      rw [show 3*(i+1)+j = 3*i+j+3 by omega]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem outside (xs : List Letter) (k : Nat) (h : 3*xs.length ≤ k) : bit xs k = false := by
  unfold bit
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [size]; exact h)]
  rfl

inductive Phase where
  | valid
  | left (valid : Bool)
  | right (valid first : Bool)

/-- All registers range over finite sets. Each payload field is emitted
    while the corresponding field of the following letter is sampled. -/
inductive Circuit where
  | stop
  | seek (q : State) (d : Dir) (w : Bool)
  | busy (q : State) (d : Dir) (scan : Bool) (mode : Mode) (phase : Phase)
  | done (q : State) (scan : Bool)

abbrev Reg := Option (State × Bool)

def boot : Reg → Circuit
  | none => .stop
  | some (q,b) =>
    match u15 q b with
    | none => .stop
    | some ins => .seek ins.next ins.dir ins.write

def init (f : Frame) := boot (some (f.state,f.bit))

def readout : Circuit → Reg
  | .done q b => some (q,b)
  | _ => none

def commit (q : State) (d : Dir) (scan : Bool) (mode : Mode) (x : Token) : Circuit :=
  let next := fun b => Circuit.busy q d b (tick d mode x).1 .valid
  match mode with
  | .pad | .done => .done q scan
  | .wait _ => next (take d (x.getD zero))
  | _ => next scan

def flag : Mode → Bool
  | .run .. | .tail _ | .pad => true
  | _ => false

/-- Just one projection of this pair is requested at a time. The
    corresponding lookahead bit is already at the input pin. -/
def payload (d : Dir) (m : Mode) (h v : Bool) : Letter :=
  match m with
  | .run w _ => join d w (if h then (v,v) else zero)
  | .tail w => join d w zero
  | _ => zero

def step : Circuit → Bool → Circuit × Bool
  | .stop,_ => (.stop,false)
  | .done q b,_ => (.done q b,false)
  | .seek q d w,false => (.seek q d w,false)
  | .seek q d w,true => (.busy q d false (.wait w) (.left true),false)
  | .busy q d b m .valid,h => (.busy q d b m (.left h),flag m)
  | .busy q d b m (.left h),x => (.busy q d b m (.right h x),(payload d m h x).1)
  | .busy q d b m (.right h x),y =>
    (commit q d b m (if h then some (x,y) else none),(payload d m h y).2)

def drive (s : Circuit) (u : Nat → Bool) : Nat → Circuit
  | 0 => s
  | k+1 => (step (drive s u k) (u k)).1

def write (s : Circuit) (u : Nat → Bool) (k : Nat) := (step (drive s u k) (u k)).2

theorem halt (f : Frame) (h : advance f = none) : init f = .stop := by
  unfold advance at h
  cases e : u15 f.state f.bit with
  | none => simp [init,boot,e]
  | some ins => simp [e] at h

theorem stopped (u : Nat → Bool) (k : Nat) :
    drive .stop u k = .stop ∧ write .stop u k = false := by
  have h : drive .stop u k = .stop := by
    induction k with
    | zero => rfl
    | succ k ih => rw [drive,ih]; rfl
  exact ⟨h,by rw [write,h]; rfl⟩

/- The remaining constructions are for verification only. -/
def run : Circuit → List Bool → Circuit × List Bool
  | s,[] => (s,[])
  | s,x::xs =>
    let (t,y) := step s x
    let (endState,ys) := run t xs
    (endState,y::ys)

private def capture (u : Nat → Bool) (p : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => u p :: capture u (p+1) n

private theorem flush (q : State) (d : Dir) (b : Bool) (u : Nat → Bool) (p : Nat)
    (w : Bool) (x : Letter) (xs : List Letter) :
    run (.busy q d b (.run w (carry d x)) .valid)
        (encode xs ++ false :: capture u p 8) =
      (.done q b,encode (sweep d w (x :: xs))) := by
  induction xs generalizing w x with
  | nil => rfl
  | cons y ys ih =>
    have left : (payload d (.run w (carry d x)) true y.1).1 = (join d w y).1 :=
      by cases d <;> rfl
    have right : (payload d (.run w (carry d x)) true y.2).2 = (join d w y).2 :=
      by cases d <;> rfl
    change (let z := run (.busy q d b (.run (carry d x) (carry d y)) .valid)
                (encode ys ++ false :: capture u p 8)
            (z.1,true :: (payload d (.run w (carry d x)) true y.1).1 ::
              (payload d (.run w (carry d x)) true y.2).2 :: z.2)) = _
    rw [ih,left,right]
    rfl

private theorem sweep_run (q : State) (d : Dir) (w : Bool) (u : Nat → Bool) (p : Nat)
    (xs : List Letter) (ne : xs ≠ []) (g : Nat) :
    run (.seek q d w) (List.replicate g false ++ encode xs ++ false :: capture u p 8) =
      (.done q (take d (xs.headD zero)),List.replicate (g+3) false ++ encode (sweep d w xs)) := by
  induction g with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      change (let z := run (.busy q d (take d x) (.run w (carry d x)) .valid)
                (encode xs ++ false :: capture u p 8)
              (z.1,false::false::false::z.2)) = _
      rw [flush]
      rfl
  | succ g ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append,run]
    simp only [step,ih]
    rfl

private theorem grab (u : Nat → Bool) (p n : Nat) (xs : List Bool)
    (len : xs.length = n) (agree : ∀ k < n, u (p+k) = xs.getD k false) :
    capture u p n = xs := by
  induction n generalizing xs p with
  | zero => simp at len; subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [capture]
      congr 1
      · exact agree 0 (by omega)
      · apply ih _ _ (by simpa using len)
        intro k hk
        rw [show p+1+k=p+(k+1) by omega]
        exact agree _ (Nat.succ_lt_succ hk)

private theorem extend_capture (u : Nat → Bool) (p a b : Nat) :
    capture u p (a+b) = capture u p a ++ capture u (p+a) b := by
  induction a generalizing p with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add,capture,capture,ih,List.cons_append,
                      show p+1+a=p+(a+1) by omega]

private theorem extend_run (s : Circuit) (xs ys : List Bool) :
    run s (xs ++ ys) =
      let a := run s xs
      let b := run a.1 ys
      (b.1, a.2 ++ b.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,run,ih]

private theorem trace_state (s : Circuit) (u : Nat → Bool) (n : Nat) :
    (run s (capture u 0 n)).1 = drive s u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extend_capture,extend_run,drive]
    simp only [ih,Nat.zero_add,capture,run]

private theorem trace_size (s : Circuit) (u : Nat → Bool) (p n : Nat) :
    (run s (capture u p n)).2.length = n := by
  induction n generalizing s p with
  | zero => rfl
  | succ n ih => simp only [capture,run,List.length_cons,ih]

private theorem trace_bit (s : Circuit) (u : Nat → Bool) (k n : Nat) (lt : k<n) :
    write s u k = (run s (capture u 0 n)).2.getD k false := by
  conv => rhs; rw [show n=k+(n-k) by omega,extend_capture,extend_run]
  simp only [trace_state,List.getD_eq_getElem?_getD,Nat.zero_add]
  rw [List.getElem?_append_right (by rw [trace_size]; omega),trace_size,Nat.sub_self]
  rw [show n-k=n-k-1+1 by omega,capture,run]
  rfl

private theorem after_done (s : Circuit) (u : Nat → Bool) (q : State) (b : Bool) (n k : Nat)
    (h : drive s u n = .done q b) (le : n ≤ k) : drive s u k = .done q b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact h
  | succ k ih => rw [←Nat.add_assoc,drive,ih]; rfl

private theorem aligned (g : Nat) (xs : List Letter) (k : Nat) :
    (List.replicate g false ++ encode xs).getD k false =
    if k < g then false else bit xs (k-g) := by
  rw [List.getD_eq_getElem?_getD]
  split
  next lt =>
    rw [List.getElem?_append_left (by simpa),List.getElem?_replicate,if_pos lt]
    rfl
  next ge =>
    rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),List.length_replicate]
    rfl

/-- The controller searches for the first high validity bit. The first
    missing one ends the input. For every continuation it produces the
    successor bit stream with three samples of latency, then stays silent. -/
theorem round (f y : Frame) (h : advance f = some y) (ne : f.row ≠ []) (g : Nat)
    (u : Nat → Bool) (pre : ∀ i < g, u i = false)
    (data : ∀ i < 3*f.row.length, u (g+i) = bit f.row i)
    (blank : u (g+3*f.row.length) = false) :
    (∀ k, g+3*f.row.length+9 ≤ k → drive (init f) u k = .done y.state y.bit) ∧
    (∀ k, write (init f) u k = if k < g+3 then false else bit y.row (k-(g+3))) := by
  have stream : capture u 0 (g+3*f.row.length+9) =
      List.replicate g false ++ encode f.row ++ false :: capture u (g+3*f.row.length+1) 8 := by
    have start : capture u 0 g = List.replicate g false := by
      apply grab _ _ _ _ (List.length_replicate)
      intro k hk
      simp [pre k hk,List.getD,hk]
    rw [extend_capture,extend_capture,start,Nat.zero_add,Nat.zero_add,
      grab u g _ (encode f.row) (size _) data,capture,blank]
  have output : run (init f) (capture u 0 (g+3*f.row.length+9)) =
      (.done y.state y.bit,List.replicate (g+3) false ++ encode y.row) := by
    rw [stream]
    unfold advance at h
    cases ins : u15 f.state f.bit with
    | none => simp [ins] at h
    | some m =>
      simp only [ins,Option.map,Option.some.injEq] at h
      subst y
      simp only [init,boot,ins,sweep_run _ _ _ _ _ _ ne]
  have done : drive (init f) u (g+3*f.row.length+9) = .done y.state y.bit := by
    rw [← trace_state,output]
  have stable := fun k => after_done _ _ _ _ _ k done
  refine ⟨stable,fun k => ?_⟩
  rw [←aligned]
  rcases Nat.lt_or_ge k (g+3*f.row.length+9) with early|late
  · rw [trace_bit _ _ _ _ early,output]
  · have len := trace_size (init f) u 0 (g+3*f.row.length+9)
    rw [output] at len
    simp only at len
    rw [write,stable k late,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    rfl

#print axioms round
#print axioms halt
#print axioms stopped
end Stream15.Serial
