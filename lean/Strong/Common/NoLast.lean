import U15

/-! Word-level control for the three-field port in Together.lean.
Each token consists of validity and two payload bits. The first blank
after any valid data flushes the pending pair, so a separate last bit
is unnecessary. This is a sweep theorem independent of serialization
and geometry. The installed circuit still uses Engine.lean. -/
namespace Stream15.NoLast
open Rule54Lean Tag SourceMachine

abbrev Token := Option Letter

def packet (xs : List Letter) : List Token := xs.map some

inductive Mode where
  | wait (w : Bool)
  | run (w pending : Bool)
  | tail (w : Bool)
  | pad
  | done
  deriving Repr

def tick (d : Dir) : Mode → Token → Mode × Token
  | .wait w,none => (.wait w,none)
  | .wait w,some x => (.run w (carry d x),none)
  | .run w p,some y => (.run p (carry d y),some (join d w y))
  | .run w p,none => (.tail p,some (join d w zero))
  | .tail w,_ => (.pad,some (join d w zero))
  | .pad,_ => (.done,some zero)
  | .done,_ => (.done,none)

def play (d : Dir) : Mode → List Token → Mode × List Token
  | s,[] => (s,[])
  | s,y::ys =>
    let (s',v) := tick d s y
    let (f,vs) := play d s' ys
    (f,v::vs)

theorem running (d : Dir) (w : Bool) (x : Letter)
    (xs : List Letter) (a b : Token) :
    play d (.run w (carry d x)) (packet xs ++ [none,a,b]) =
    (.done,packet (sweep d w (x::xs))) := by
  induction xs generalizing w x with
  | nil => rfl
  | cons y ys ih =>
    change (let z := play d (.run (carry d x) (carry d y)) (packet ys ++ [none,a,b])
            (z.1,some (join d w y)::z.2)) = _
    rw [ih]; rfl

theorem control (d : Dir) (w : Bool) (xs : List Letter) (h : xs ≠ [])
    (g : Nat) (a b : Token) :
    play d (.wait w) (List.replicate g none ++ packet xs ++ [none,a,b]) =
    (.done,List.replicate g none ++ none :: packet (sweep d w xs)) := by
  induction g with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.replicate_zero,List.nil_append,packet,List.map_cons,List.cons_append,play,tick]
      rw [show xs.map some = packet xs from rfl,running]; rfl
  | succ g ih =>
    simp only [List.replicate_succ,List.cons_append,play,tick,ih]

/-- The other input latch samples just once, on the first valid reply. -/
def latch (d : Dir) : List Token → Bool
  | [] => false
  | none::xs => latch d xs
  | some x::_ => take d x

theorem play_append (d : Dir) (u : Mode) (xs ys : List Token) :
    play d u (xs++ys) =
    let a := play d u xs
    let b := play d a.1 ys
    (b.1,a.2++b.2) := by
  induction xs generalizing u with
  | nil => simp [play]
  | cons x xs ih => simp only [List.cons_append,play,ih]

theorem quiet (d : Dir) (xs : List Token) :
    play d .done xs = (.done,List.replicate xs.length none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [play,tick,ih,List.length_cons,List.replicate_succ]

theorem latch_append (d : Dir) (g : Nat) (xs : List Letter) (ne : xs≠[])
    (ys : List Token) :
    latch d (List.replicate g none ++ packet xs ++ ys) = take d (xs.headD zero) := by
  induction g with
  | zero => cases xs with
    | nil => contradiction
    | cons x xs => rfl
  | succ g ih => simpa only [List.replicate_succ,List.cons_append,latch] using ih

theorem extended (d : Dir) (w : Bool) (xs : List Letter) (ne : xs ≠ [])
    (g : Nat) (a b : Token) (ys : List Token) :
    let all := List.replicate g none ++ packet xs ++ [none,a,b] ++ ys
    play d (.wait w) all =
      (.done,(List.replicate g none ++ none :: packet (sweep d w xs)) ++
        List.replicate ys.length none) ∧
    latch d all = take d (xs.headD zero) := by
  constructor
  · simp only [play_append _ _ (_ ++ [none,a,b]) ys,control _ _ _ ne,quiet]
  · rw [List.append_assoc _ [none,a,b],latch_append _ _ _ ne]

#print axioms extended
end Stream15.NoLast
