import U15
import Archive

/- A finite-state transducer for the stream of replies. A symbol occupies
one read opportunity every three slots. Each command takes three more
slots to reach its line. The first reply supplies the scanned bit for
the new control state. There is no time or length counter. -/
namespace Stream15
open Rule54Lean Tag SourceMachine
open CA.Echo CA.Echo.Bank CA.Diagonal.Pair.Echo

abbrev Sample := Option (Letter × Bool)
def packet : List Letter → List Sample
  | [] => []
  | x::xs => some (x,xs.isEmpty) :: packet xs

theorem size_packet (xs : List Letter) : (packet xs).length = xs.length := by
  induction xs <;> simp_all [packet]

inductive Mode where
  | wait (w : Bool)
  | run (w : Bool) (x : Letter)
  | flush (w : Bool) (x : Letter)
  | tail (w : Bool)
  | pad
  | done
  deriving Repr

def consume (w : Bool) (x : Letter) (last : Bool) : Mode :=
  if last then .flush w x else .run w x

def tick (d : Dir) : Mode → Sample → Mode × Sample
  | .wait w,none => (.wait w,none)
  | .wait w,some (x,last) => (consume w x last,none)
  | .run w x,some (y,last) => (consume (carry d x) y last,some (join d w y,false))
  | .run _ x,none => (.run (carry d x) x,none)
  | .flush w x,_ => (.tail (carry d x),some (join d w zero,false))
  | .tail w,_ => (.pad,some (join d w zero,false))
  | .pad,_ => (.done,some (zero,true))
  | .done,_ => (.done,none)

def play (d : Dir) : Mode → List Sample → Mode × List Sample
  | s,[] => (s,[])
  | s,y::ys =>
    let (s',v) := tick d s y
    let (f,vs) := play d s' ys
    (f,v::vs)

theorem sweep_nonempty (d : Dir) (w : Bool) (xs : List Letter) :
    (sweep d w xs).isEmpty = false := by cases xs <;> rfl

theorem running (d : Dir) (w : Bool) (x : Letter)
    (xs : List Letter) (a b c : Sample) :
    play d (consume w x xs.isEmpty) (packet xs ++ [a,b,c]) =
    (.done,packet (sweep d w (x::xs))) := by
  induction xs generalizing w x with
  | nil => rfl
  | cons y ys ih =>
    rw [packet,List.cons_append,play,sweep,packet,sweep_nonempty]
    change (let z := play d (consume (carry d x) y ys.isEmpty) (packet ys ++ [a,b,c])
            (z.1,some (join d w y,false)::z.2)) = _
    rw [ih]; rfl

theorem control (d : Dir) (w : Bool) (xs : List Letter) (h : xs ≠ [])
    (g : Nat) (a b c : Sample) :
    play d (.wait w) (List.replicate g none ++ packet xs ++ [a,b,c]) =
    (.done,List.replicate g none ++ none :: packet (sweep d w xs)) := by
  induction g with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.replicate_zero,List.nil_append,packet,List.cons_append,play,tick]
      rw [running]
  | succ g ih =>
    simp only [List.replicate_succ,List.cons_append,play,tick,ih]

/-- The other input latch samples just once, on the first valid reply. -/
def latch (d : Dir) : List Sample → Bool
  | [] => false
  | none::xs => latch d xs
  | some (x,_)::_ => take d x

theorem head_latch (d : Dir) (xs : List Letter) (h : xs ≠ [])
    (g : Nat) (a b c : Sample) :
    latch d (List.replicate g none ++ packet xs ++ [a,b,c]) =
    take d (xs.headD zero) := by
  induction g with
  | zero => cases xs with
    | nil => contradiction
    | cons x xs => rfl
  | succ g ih => simpa only [List.replicate_succ,List.cons_append,latch] using ih

abbrev Rows := Nat → List Letter
def valid (v : Sample) := v.isSome
def side (v : Sample) : Letter := (v.getD (zero,false)).1
def last (v : Sample) : Bool := (v.getD (zero,false)).2

def track (f : Sample → Bool) (rows : Rows) : Data :=
  fun n i => f ((packet (rows n)).getD i none)

def reply (m s n : Nat) (rows : Rows) (q : Nat) : Sample :=
  let read := fun f => echo (archive m 6 s n (track f rows)) q
  if read valid then some ((read (fun v => (side v).1),
    read (fun v => (side v).2)),read last) else none

def times (m n i : Nat) := slot m 6 n i + start m n

theorem recovered {m s : Nat} (big : (2*(2*6+3*(s+4))+1) ≤ 2^m)
    (rows : Rows) (n i : Nat) (ok : i<s+2*n) :
    reply m s n rows (times m n i) = (packet (rows n)).getD i none := by
  have k (f : Sample → Bool) := read_archive big (by decide) (track f rows) n i ok
  simp only [reply,times,k,track]
  cases (packet (rows n)).getD i none with
  | none => rfl
  | some v => rfl

theorem prior {m s : Nat} (big : (2*(2*6+3*(s+4))+1) ≤ 2^m)
    (rows : Rows) (n i : Nat) (ok : i<2*(n+1)) :
    reply m s n rows (2*start m n+3*i) = none := by
  have t := canonical big (track valid rows) n
  have a := wait_zero (j:=start m n+3*i) big (by decide) t (by omega)
    (by unfold slot; omega) (by omega)
  rw [show start m n+3*i+start m n=2*start m n+3*i by omega] at a
  simp [reply,a]

def samples (f : Nat → Sample) (q : Nat) : Nat → List Sample
  | 0 => []
  | n+1 => f q :: samples f (q+3) n

theorem slice (f : Nat → Sample) (q n : Nat) (xs : List Sample)
    (len : xs.length=n) (points : ∀ i<n, f (q+3*i) = xs.getD i none) :
    samples f q n = xs := by
  induction n generalizing q xs with
  | zero => simp at len; rw [len]; rfl
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [samples]
      congr 1
      · exact points 0 (by omega)
      · apply ih _ _ (by simpa using len)
        intro i h
        rw [show q+3+3*i=q+3*(i+1) by omega]
        exact points (i+1) (by omega)

theorem split (f : Nat → Sample) (q a b : Nat) :
    samples f q (a+b) = samples f q a ++ samples f (q+3*a) b := by
  induction a generalizing q with
  | zero => simp [samples]
  | succ a ih =>
    rw [Nat.succ_add,samples,samples,ih,List.cons_append,show q+3+3*a=q+3*(a+1) by omega]


def incoming (m s n : Nat) (rows : Rows) :=
  samples (reply m s n rows) (2*start m n) (2*(n+1)+(s+2*n)+3)

theorem receive {m s : Nat} (big : (2*(2*6+3*(s+4))+1) ≤ 2^m)
    (rows : Rows) (n : Nat) (len : (rows n).length=s+2*n) :
    ∃ a b c : Sample, incoming m s n rows =
      List.replicate (2*(n+1)) none ++ packet (rows n) ++ [a,b,c] := by
  unfold incoming
  rw [split,split]
  have first : samples (reply m s n rows) (2*start m n) (2*(n+1)) =
      List.replicate (2*(n+1)) none := by
    apply slice _ _ _ _ (by simp)
    intro i hi
    rw [prior big rows n i hi]
    simp [List.getD,List.getElem?_replicate]
    split <;> rfl
  have next : samples (reply m s n rows) (2*start m n+3*(2*(n+1))) (s+2*n) =
      packet (rows n) := by
    apply slice _ _ _ _ (by rw [size_packet,len])
    intro i hi
    rw [show 2*start m n+3*(2*(n+1))+3*i=times m n i by unfold times slot; omega]
    exact recovered big rows n i hi
  rw [first,next,samples,samples,samples,samples]
  exact ⟨_,_,_,rfl⟩

structure Output where
  state : State
  bit : Bool
  mode : Mode
  symbols : List Sample

def evaluate (u : State) (bit : Bool) (t : List Sample) : Option Output :=
  (u15 u bit).map fun ins =>
    let r := play ins.dir (.wait ins.write) t
    ⟨ins.next,latch ins.dir t,r.1,r.2⟩

def send (n : Nat) (f : Frame) : Output :=
  ⟨f.state,f.bit,.done,List.replicate (2*(n+1)) none ++ none::packet f.row⟩

theorem physical_schedule (m n i : Nat) :
    times m n i+3+3=slot m 6 (n+1) i := by
  exact offset m 6 n i

/-- The real echo stream, including a growing quiet prefix and three
unspecified samples after the end flag, drives the next command stream.
No length, index or round number enters the finite-state function evaluate. -/
theorem round {m s : Nat} (big : (2*(2*6+3*(s+4))+1) ≤ 2^m)
    (pos : 0<s) (rows : Rows) (n : Nat) (len : (rows n).length = s+2*n)
    (u : State) (bit : Bool) :
    evaluate u bit (incoming m s n rows) =
      (advance ⟨u,bit,rows n⟩).map (send n) := by
  obtain ⟨a,b,c,e⟩ := receive big rows n len
  have ne : rows n ≠ [] := by intro h; rw [h] at len; simp at len; omega
  rw [e]
  unfold evaluate advance
  simp only
  cases u15 u bit with
  | none => rfl
  | some ins =>
    simp only [Option.map,control _ _ _ ne,head_latch _ _ ne]; rfl

theorem size_sweep (d : Dir) (w : Bool) (xs : List Letter) :
    (sweep d w xs).length = xs.length+2 := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => rw [sweep,List.length_cons,ih,List.length_cons]

/-- The frame-indexed trace is used only as the invariant of the proof.
After halting, define a dummy row for convenient total indexing. -/
def after (f : Frame) : Frame :=
  (advance f).getD ⟨f.state,f.bit,f.row++[zero,zero]⟩

def frame (f : Frame) : Nat → Frame
  | 0 => f
  | n+1 => frame (after f) n

theorem size_frame (f : Frame) (n : Nat) :
    (frame f n).row.length = f.row.length+2*n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [frame,ih]
    unfold after advance
    cases u15 f.state f.bit <;> simp [size_sweep] <;> omega

def rowsOf (f : Frame) : Rows := fun n => (frame f n).row

def report (m : Nat) (f : Frame) (n : Nat) :=
  let g := frame f n
  evaluate g.state g.bit (incoming m f.row.length n (rowsOf f))

theorem execution (m : Nat) (f : Frame) (n : Nat)
    (big : (2*(2*6+3*(f.row.length+4))+1) ≤ 2^m) (pos : 0<f.row.length) :
    report m f n = (advance (frame f n)).map (send n) :=
  round big pos (rowsOf f) n (size_frame f n) _ _

theorem halts (f : Frame) :
    (∃ k, StopsIn advance k f) ↔ ∃ n, advance (frame f n)=none := by
  constructor
  · rintro ⟨k,h⟩
    induction h with
    | stop h => exact ⟨0,h⟩
    | more e _ ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,by simpa only [frame,after,e,Option.getD_some] using hn⟩
  · rintro ⟨n,h⟩
    induction n generalizing f with
    | zero => exact ⟨0,.stop h⟩
    | succ n ih =>
      cases e : advance f with
      | none => exact ⟨0,.stop e⟩
      | some g =>
        simp only [frame,after,e,Option.getD_some] at h
        obtain ⟨k,b⟩ := ih g h
        exact ⟨k+1,.more e b⟩

theorem echo_reduction {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)
    (m : Nat) (big : (2*(2*6+3*((input M z).row.length+4))+1) ≤ 2^m) :
    (∃ t, StopsIn (U15Universal.sourceStep M) t z) ↔
      ∃ n, report m (input M z) n = none := by
  have pos : 0 < (input M z).row.length := by
    simp [input,encode,length,width]
  rw [universal,halts]
  apply exists_congr
  intro n
  rw [execution m _ n big pos]
  cases advance (frame (input M z) n) <;> simp

#print axioms round
#print axioms execution
#print axioms echo_reduction
end Stream15
