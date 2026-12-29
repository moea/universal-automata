import TuringTracks
import TuringControl

/-! Assembly of finite-control routines. At a boundary between routines
the head is at work position zero. The tape may have grown, but the
number of allocated columns never exceeds K. One further position is
available for detecting the first blank. -/
namespace Detector.TM
open Tracks

abbrev Code (n : Nat) := Prog (Sym n)

variable {n K i j l d x y : Nat} {w a b : List Bool} {p q : Code n} {v u t : Regs}

def Sim (w : List Bool) (K : Nat) (p : Code n) (v : Regs) (i : Nat) (a : List Bool)
    (u : Regs) (j : Nat) : Prop :=
  ∀ k, k ≤ K → (∀ r, v r < 2^k) → i ≤ w.length+1 →
    ∃ k' ≤ K, (∀ r, u r < 2^k') ∧ j ≤ w.length+1 ∧
      p.Exec w (K+1) (data n k i v) a (data n k' j u)

theorem Sim.skip : Sim w K (Prog.skip : Code n) v i [] v i :=
  fun k le fit hi => ⟨k,le,fit,hi,Prog.skip_exec (Nat.zero_lt_succ _)⟩

theorem Sim.seq (h : Sim w K p v i a u j) (g : Sim w K q u j b t l) :
    Sim w K (Prog.seq p q) v i (a++b) t l := by
  intro k le fit hi
  obtain ⟨r,hr,s,hj,f⟩ := h k le fit hi
  obtain ⟨r',hr',s',hl,f'⟩ := g r hr s hj
  exact ⟨r',hr',s',hl,Prog.seq_exec hi f f'⟩

theorem Sim.thenDo (h : Sim w K p v i [] u j) (g : Sim w K q u j b t l) :
    Sim w K (Prog.seq p q) v i b t l := h.seq g

theorem Sim.finish (h : Sim w K p v i a u j) (g : Sim w K q u j [] t l) :
    Sim w K (Prog.seq p q) v i a t l := by simpa using h.seq g

theorem Sim.op {o : Op} (hd : d < n) (ho : o.bound < n) (hv : o.valid v)
    (cap : o.eval v < 2^K) :
    Sim w K (assign n d o) v i [] (put v d (o.eval v)) i := by
  intro k le fit hi
  obtain ⟨k',le',fit',h⟩ := assign_exec w hi hd ho hv le fit cap
  exact ⟨k',le',fit',hi,h⟩

theorem Sim.write (e : Bool) :
    Sim w K (Prog.io .stay (some e) : Code n) v i [e] v i := by
  intro k le fit hi
  refine ⟨k,le,fit,hi,?_⟩
  have h := Prog.io_exec (d:=.stay) (e:=some e) (w:=w) (a:=data n k i v)
    (L:=K+1) (Nat.zero_lt_succ _)
  simpa only [data_input,Dir.move,Nat.min_eq_left hi,Option.toList_some] using h

theorem Sim.move (dir : Dir) (hj : j = min (dir.move i) (w.length+1)) :
    Sim w K (Prog.io dir none : Code n) v i [] v j := by
  subst j
  exact fun k le fit _ => ⟨k,le,fit,Nat.min_le_right _ _,Prog.io_exec (Nat.zero_lt_succ _)⟩

def inputTest (f : Input → Bool) (p q : Code n) :=
  Prog.branch (fun c _ => f c) p q

theorem Sim.inputYes {f : Input → Bool} (e : f (read w i) = true)
    (h : Sim w K p v i a u j) : Sim w K (inputTest f p q) v i a u j := by
  intro k le fit hi
  obtain ⟨r,hr,s,hj,g⟩ := h k le fit hi
  exact ⟨r,hr,s,hj,Prog.yes_exec hi e g⟩

theorem Sim.inputNo {f : Input → Bool} (e : f (read w i) = false)
    (h : Sim w K q v i a u j) : Sim w K (inputTest f p q) v i a u j := by
  intro k le fit hi
  obtain ⟨r,hr,s,hj,g⟩ := h k le fit hi
  exact ⟨r,hr,s,hj,Prog.no_exec hi e g⟩

/-- Track zero is reserved for the comparison bit. Clear it on entry
to the true arm. In the false arm the comparison already cleared it. -/
def flag (n : Nat) (_ : Input) (s : Sym n) := low n 0 s

def less (x y : Nat) (p q : Code n) : Code n :=
  Prog.seq (assign n 0 (.lt x y))
    (Prog.branch (flag n) (Prog.seq (assign n 0 .zero) p) q)

def repeatLess (x y : Nat) (p : Code n) : Code n :=
  Prog.whileTest (assign n 0 (.lt x y)) (flag n) (Prog.seq (assign n 0 .zero) p)

private theorem put_zero (h : v 0 = 0) : put v 0 0 = v := by
  funext r
  by_cases e : r = 0 <;> simp [put,e,h]

private theorem testTrue (hx : x < n) (hy : y < n) (space : 1 < 2^K)
    (h : v x < v y) :
    Sim w K (assign n 0 (.lt x y)) v i [] (put v 0 1) i := by
  simpa only [Op.eval,decide_eq_true h,Bool.toNat_true] using
    Sim.op (w:=w) (K:=K) (i:=i) (o:=.lt x y) (v:=v) (d:=0)
      (by omega : 0 < n) (by simp [Op.bound]; omega) trivial (by simp [Op.eval,h,space])

private theorem testFalse (hx : x < n) (hy : y < n) (hz : v 0 = 0)
    (h : ¬ v x < v y) :
    Sim w K (assign n 0 (.lt x y)) v i [] v i := by
  simpa [Op.eval,h,put_zero hz] using
    Sim.op (w:=w) (K:=K) (i:=i) (o:=.lt x y) (v:=v) (d:=0)
      (by omega : 0 < n) (by simp [Op.bound]; omega) trivial (by simp [Op.eval,h,Nat.two_pow_pos])

private theorem clear (hn : 0 < n) (hz : v 0 = 0) :
    Sim w K (assign n 0 .zero) (put v 0 1) i [] v i := by
  have e : put (put v 0 1) 0 0 = v := by
    funext r
    by_cases h : r = 0 <;> simp [put,h,hz]
  simpa only [Op.eval,e] using Sim.op (w:=w) (K:=K) (i:=i) (o:=.zero) (v:=put v 0 1)
    hn hn trivial (Nat.two_pow_pos _)

theorem Sim.yes (hx : x < n) (hy : y < n) (space : 1 < 2^K) (hz : v 0 = 0)
    (ht : v x < v y) (h : Sim w K p v i a u j) : Sim w K (less x y p q) v i a u j := by
  apply (testTrue hx hy space ht).thenDo
  intro k le fit hi
  obtain ⟨r,hr,s,hj,g⟩ := ((clear (by omega : 0 < n) hz).thenDo h) k le fit hi
  refine ⟨r,hr,s,hj,Prog.yes_exec hi ?_ g⟩
  change low n 0 ((data n k i (put v 0 1)).tape 0) = true
  rw [low_data (by omega) fit]
  rfl

theorem Sim.no (hx : x < n) (hy : y < n) (hz : v 0 = 0)
    (ht : ¬v x < v y) (h : Sim w K q v i a u j) : Sim w K (less x y p q) v i a u j := by
  apply (testFalse hx hy hz ht).thenDo
  intro k le fit hi
  obtain ⟨r,hr,s,hj,g⟩ := h k le fit hi
  refine ⟨r,hr,s,hj,Prog.no_exec hi ?_ g⟩
  change low n 0 ((data n k i v).tape 0) = false
  rw [low_data (by omega) fit,hz]
  rfl

theorem Sim.done (hx : x < n) (hy : y < n) (hz : v 0 = 0)
    (ht : ¬v x < v y) : Sim w K (repeatLess x y p) v i [] v i := by
  intro k le fit hi
  obtain ⟨r,hr,s,_,g⟩ := (testFalse hx hy hz ht (w:=w) (K:=K) (i:=i)) k le fit hi
  refine ⟨r,hr,s,hi,Prog.whileTest_done hi g ?_⟩
  change low n 0 ((data n r i v).tape 0) = false
  rw [low_data (by omega) s,hz]
  rfl

theorem Sim.more (hx : x < n) (hy : y < n) (space : 1 < 2^K) (hz : v 0 = 0)
    (ht : v x < v y) (h : Sim w K p v i a u j) (g : Sim w K (repeatLess x y p) u j b t l) :
    Sim w K (repeatLess x y p) v i (a++b) t l := by
  intro k le fit hi
  obtain ⟨r,hr,s,_,f⟩ := (testTrue hx hy space ht (w:=w) (i:=i)) k le fit hi
  obtain ⟨r',hr',s',hj,f'⟩ := ((clear (by omega : 0 < n) hz).thenDo h) r hr s hi
  obtain ⟨r'',hr'',s'',hl,f''⟩ := g r' hr' s' hj
  refine ⟨r'',hr'',s'',hl,Prog.whileTest_more hi f ?_ f' f''⟩
  change low n 0 ((data n r i (put v 0 1)).tape 0) = true
  rw [low_data (by omega) s]
  rfl

def inputLoop (f : Input → Bool) (p : Code n) := Prog.loop (fun c _ => f c) p

theorem Sim.inputDone {f : Input → Bool} (e : f (read w i) = false) :
    Sim w K (inputLoop f p) v i [] v i :=
  fun k le fit hi => ⟨k,le,fit,hi,Prog.done_exec (Nat.zero_lt_succ _) e⟩

theorem Sim.inputMore {f : Input → Bool} (e : f (read w i) = true)
    (h : Sim w K p v i a u j) (g : Sim w K (inputLoop f p) u j b t l) :
    Sim w K (inputLoop f p) v i (a++b) t l := by
  intro k le fit hi
  obtain ⟨r,hr,s,hj,f⟩ := h k le fit hi
  obtain ⟨r',hr',s',hl,f'⟩ := g r hr s hj
  exact ⟨r',hr',s',hl,Prog.more_exec hi e f f'⟩

/-- Tracks 0–5 hold the comparison bit, zero, one, input length,
saturation limit and scratch. User registers follow these six. -/
def store (v : Regs) (m B s : Nat) : Regs
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => m
  | 4 => B
  | 5 => s
  | j+6 => v j

theorem put_reg (v : Regs) (m B s d b : Nat) :
    put (store v m B s) (d+6) b = store (put v d b) m B s := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | j+6 => simp [put,store]

theorem put_tmp (v : Regs) (m B s b : Nat) :
    put (store v m B s) 5 b = store v m B b := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | j+6 => simp [put,store]

end Detector.TM
