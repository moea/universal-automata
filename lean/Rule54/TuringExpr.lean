import TuringCmd

/-! Compile a writer into a fixed register program. Registers 0 and 1 store
the constants 0 and 1. An expression reads two arguments below d and returns
in d. All other scratch registers have larger indices. The program reuses
the same scratch registers at every iteration of each loop. -/
namespace Detector.TM
open Loader

namespace Compiler

private def update (parity : Bool) (a t : Nat) : Cmd :=
  if parity then
    .branch 0 t (.branch 1 t .skip (.set a (.sub 1 a))) .skip
  else .set a (.add a t)

private def fold (parity : Bool) (d : Nat) (n body : Cmd) : Cmd :=
  .seq n (.seq (.set (d+1) (.lit 0)) (.seq
    (.loop 0 d (.seq (.set d (.sub d 1)) (.seq body (update parity (d+1) (d+2)))))
    (.set d (.copy (d+1)))))

/-- Static register allocation. The two argument slots can coincide. -/
def compile : Expr → Nat → Nat → Nat → Cmd
  | .x, x, _, d => .set d (.copy x)
  | .y, _, y, d => .set d (.copy y)
  | .size, _, _, d => .set d .size
  | .lit k, _, _, d => .set d (.lit k)
  | .read a, x, y, d => .seq (compile a x y d) (.set d (.read d))
  | .table t a, x, y, d => .seq (compile a x y d) (.set d (.table t d))
  | .round a, x, y, d => .seq (compile a x y d) (.set d (.round d))
  | .add a b, x, y, d => .seq (compile a x y d)
    (.seq (compile b x y (d+1)) (.set d (.add d (d+1))))
  | .sub a b, x, y, d => .seq (compile a x y d)
    (.seq (compile b x y (d+1)) (.set d (.sub d (d+1))))
  | .band a b, x, y, d => .seq (compile a x y d)
    (.seq (compile b x y (d+1)) (.set d (.band d (d+1))))
  | .ifLt a b p q, x, y, d => .seq (compile a x y d) (.seq (compile b x y (d+1))
    (.branch d (d+1) (compile p x y d) (compile q x y d)))
  | .call a f, x, y, d => .seq (compile a x y d)
    (.seq (compile f d 0 (d+1)) (.set d (.copy (d+1))))
  | .sum n f, x, y, d => fold false d (compile n x y d) (compile f d x (d+2))
  | .parity n f, x, y, d => fold true d (compile n x y d) (compile f d x (d+2))

variable {w : List Bool} {B d x y : Nat} {v u t : Regs}

private def Keep (d : Nat) (v u : Regs) := ∀ j, j < d → u j = v j

private theorem Keep.chain (a : Keep d v u) {e : Nat} (b : Keep e u t) (h : d ≤ e) :
    Keep d v t := fun j hj => (b j (by omega)).trans (a j hj)

private theorem saved {e r : Nat} (v : Regs) (h : d ≤ e) : Keep d v (put v e r) := by
  intro j hj
  simp [put, show j ≠ e by omega]

private def Good (w : List Bool) (B : Nat) (f : Expr) : Prop :=
  ∀ (x y d : Nat) (v : Regs), x < d → y < d → 1 < d → v 0 = 0 → v 1 = 1 →
    ∃ u, Exec w B (compile f x y d) v [] u ∧ Keep d v u ∧ u d = f.eval w B (v x) (v y)

private def next (parity : Bool) (B a t : Nat) :=
  if parity then (if t = 1 then 1-a else a) else min B (a+t)

private theorem update_exec (parity : Bool) (d : Nat) (v : Regs)
    (z : v 0 = 0) (o : v 1 = 1) :
    Exec w B (update parity (d+1) (d+2)) v []
      (put v (d+1) (next parity B (v (d+1)) (v (d+2)))) := by
  have id : put v (d+1) (v (d+1)) = v := by
    funext j
    by_cases h : j = d+1 <;> simp [put,h]
  cases parity with
  | false => exact .set
  | true =>
    simp only [update,next,if_true]
    split
    · rename_i h
      apply Exec.yes (by omega)
      apply Exec.no (by omega)
      have he : 1-v (d+1) = Val.eval w B v (.sub 1 (d+1)) := by simp [Val.eval,o]
      rw [he]
      exact .set
    · rw [id]
      by_cases h : v (d+2) = 0
      · exact .no (by omega) .skip
      · exact .yes (by omega) (.yes (by omega) .skip)

private def roll (parity : Bool) (B : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => roll parity B f n (next parity B a (f n))

private theorem roll_sum (B : Nat) (f : Nat → Nat) (n a : Nat) :
    roll false B f n a = sumLoop B f n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [roll,sumLoop,ih]; rfl

private theorem roll_xor (B : Nat) (f : Nat → Nat) (n : Nat) (a : Bool) :
    roll true B f n a.toNat = (xorLoop (fun j => f j == 1) n a).toNat := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [roll,xorLoop,← ih]
    have e : next true B a.toNat (f n) = ((f n == 1) ^^ a).toNat := by
      by_cases h : f n = 1
      · cases a <;> simp [h,next]
      · have e : (f n == 1) = false := by simp [h]
        cases a <;> simp [h,e,next]
    rw [e]

private theorem looping (parity : Bool) {f : Expr} (hf : Good w B f)
    (hx : x < d) (hd : 1 < d) (v : Regs) (z : v 0 = 0) (o : v 1 = 1)
    (n : Nat) (eq : v d = n) :
    ∃ u, Exec w B (.loop 0 d (.seq (.set d (.sub d 1))
        (.seq (compile f d x (d+2)) (update parity (d+1) (d+2))))) v [] u ∧
      Keep d v u ∧
      u (d+1) = roll parity B (fun j => f.eval w B j (v x)) n (v (d+1)) := by
  induction n generalizing v with
  | zero => exact ⟨v,.done (by omega),fun _ _ => rfl,rfl⟩
  | succ n ih =>
    let a := put v d (Val.eval w B v (.sub d 1))
    have ka : Keep d v a := saved _ (by omega)
    have ea : a d = n := by simp [a,put,Val.eval,o,eq]
    have sa : a (d+1) = v (d+1) := by simp [a,put]
    obtain ⟨b,hb,kb,eb⟩ := hf d x (d+2) a (by omega) (by omega) (by omega)
      ((ka _ (by omega)).trans z) ((ka _ (by omega)).trans o)
    have keep := ka.chain kb (by omega)
    have za := (keep 0 (by omega)).trans z
    have oa := (keep 1 (by omega)).trans o
    let c := put b (d+1) (next parity B (b (d+1)) (b (d+2)))
    have ec : c (d+1) = next parity B (v (d+1)) (f.eval w B n (v x)) := by
      simp only [c,put,if_true,eb,ea,ka x hx,kb (d+1) (by omega),sa]
    have kc : Keep (d+1) b c := saved _ (by omega)
    have prev := keep.chain kc (by omega)
    have cnt : c d = n := by rw [kc _ (by omega),kb _ (by omega),ea]
    obtain ⟨u,hu,ku,eu⟩ := ih c ((prev _ (by omega)).trans z) ((prev _ (by omega)).trans o) cnt
    refine ⟨u,.more (a := []) (b := []) (by omega)
      (.seq .set (.seq hb (update_exec parity d b za oa))) hu,prev.chain ku (by omega),?_⟩
    rw [eu,prev x hx,ec,roll]

private theorem fold_exec (parity : Bool) {n f : Expr} (hn : Good w B n) (hf : Good w B f)
    (hx : x < d) (hy : y < d) (hd : 1 < d) (z : v 0 = 0) (o : v 1 = 1) :
    ∃ u, Exec w B (fold parity d (compile n x y d) (compile f d x (d+2))) v [] u ∧
      Keep d v u ∧
      u d = roll parity B (fun j => f.eval w B j (v x)) (n.eval w B (v x) (v y)) 0 := by
  obtain ⟨a,ha,ka,ea⟩ := hn x y d v hx hy hd z o
  let b := put a (d+1) (Val.eval w B a (.lit 0))
  have kb : Keep (d+1) a b := saved _ (by omega)
  have sb : b (d+1) = 0 := by simp [b,put,Val.eval]
  have keep := ka.chain kb (by omega)
  obtain ⟨u,hu,ku,eu⟩ := looping parity hf hx hd b
    ((keep _ (by omega)).trans z) ((keep _ (by omega)).trans o) _
    ((kb d (by omega)).trans ea)
  rw [sb,keep x hx] at eu
  refine ⟨_,.seq ha (.seq .set (.seq hu .set)),?_,?_⟩
  · exact (keep.chain ku (by omega)).chain (saved (d := d) _ (by omega)) (by omega)
  · simp [put,Val.eval,eu]

private theorem correct (w : List Bool) (B : Nat) (e : Expr) : Good w B e := by
  induction e <;> intro x y d v hx hy hd z o
  case x | y | size | lit =>
    exact ⟨_,.set,saved _ (by omega),by simp [put,Val.eval,Expr.eval]⟩
  case read a ia | table _ a ia | round a ia =>
    obtain ⟨u,h,k,r⟩ := ia x y d v hx hy hd z o
    exact ⟨_,.seq h .set,k.chain (saved (d := d) _ (by omega)) (by omega),
      by simp [put,Val.eval,Expr.eval,r]⟩
  case add a b ia ib | sub a b ia ib | band a b ia ib =>
    obtain ⟨u,h,k,r⟩ := ia x y d v hx hy hd z o
    obtain ⟨t,g,j,s⟩ := ib x y (d+1) u (by omega) (by omega) (by omega)
      ((k _ (by omega)).trans z) ((k _ (by omega)).trans o)
    rw [k x hx,k y hy] at s
    exact ⟨_,.seq h (.seq g .set),
      (k.chain j (by omega)).chain (saved (d := d) _ (by omega)) (by omega),
      by simp [put,Val.eval,Expr.eval,s,j d (by omega),r]⟩
  case call a f ia ih =>
    obtain ⟨u,h,k,r⟩ := ia x y d v hx hy hd z o
    obtain ⟨t,g,j,s⟩ := ih d 0 (d+1) u (by omega) (by omega) (by omega)
      ((k _ (by omega)).trans z) ((k _ (by omega)).trans o)
    rw [r,k 0 (by omega),z] at s
    exact ⟨_,.seq h (.seq g .set),
      (k.chain j (by omega)).chain (saved (d := d) _ (by omega)) (by omega),
      by simp [put,Val.eval,Expr.eval,s]⟩
  case ifLt a b p q ia ib ip iq =>
    obtain ⟨u,h,k,r⟩ := ia x y d v hx hy hd z o
    obtain ⟨t,g,j,s⟩ := ib x y (d+1) u (by omega) (by omega) (by omega)
      ((k _ (by omega)).trans z) ((k _ (by omega)).trans o)
    rw [k x hx,k y hy] at s
    have keep := k.chain j (by omega)
    have zm := (keep _ (by omega)).trans z
    have om := (keep _ (by omega)).trans o
    have rt := (j d (by omega)).trans r
    by_cases lt : t d < t (d+1)
    · obtain ⟨a,run,ka,ea⟩ := ip x y d t hx hy hd zm om
      refine ⟨a,.seq h (.seq g (.yes lt run)),keep.chain ka (by omega),?_⟩
      rw [ea,keep x hx,keep y hy,Expr.eval,← rt,← s,if_pos lt]
    · obtain ⟨a,run,ka,ea⟩ := iq x y d t hx hy hd zm om
      refine ⟨a,.seq h (.seq g (.no lt run)),keep.chain ka (by omega),?_⟩
      rw [ea,keep x hx,keep y hy,Expr.eval,← rt,← s,if_neg lt]
  case sum n f hn hf =>
    obtain ⟨u,h,k,s⟩ := fold_exec false hn hf hx hy hd z o
    exact ⟨u,h,k,(s.trans (roll_sum _ _ _ _))⟩
  case parity n f hn hf =>
    obtain ⟨u,h,k,s⟩ := fold_exec true hn hf hx hy hd z o
    exact ⟨u,h,k,s.trans (roll_xor _ _ _ false)⟩

/-- At output time, register 2 holds the length, 3 holds the next index
and 4 receives the corresponding bit expression. -/
private def stream (e : Expr) :=
  Cmd.loop 3 2 (.seq (compile e 3 0 4) (.seq (.emit 4) (.set 3 (.add 3 1))))

private theorem stream_exec (w : List Bool) (e : Expr) (n i : Nat) (v : Regs)
    (z : v 0 = 0) (o : v 1 = 1) (len : v 2 = i+n) (pos : v 3 = i) (bound : i+n ≤ B) :
    ∃ u, Exec w B (stream e) v
      (List.ofFn (fun j : Fin n => e.eval w B (i+j.val) 0 == 1)) u := by
  induction n generalizing i v with
  | zero =>
    rw [List.ofFn_zero]
    exact ⟨v,.done (by omega)⟩
  | succ n ih =>
    obtain ⟨a,ha,ka,ea⟩ := correct w B e 3 0 4 v (by decide) (by decide) (by decide) z o
    rw [pos,z] at ea
    let b := put a 3 (Val.eval w B a (.add 3 1))
    have kb : Keep 3 a b := saved _ (by omega)
    have prev : Keep 3 v b := fun j hj => (kb j hj).trans (ka j (by omega))
    have eb : b 3 = i+1 := by
      simp only [b,put,if_true,Val.eval,ka 3 (by decide),ka 1 (by decide),pos,o]
      omega
    obtain ⟨u,hu⟩ := ih (i+1) b ((prev _ (by decide)).trans z)
      ((prev _ (by decide)).trans o) (by rw [prev _ (by decide),len]; omega) eb (by omega)
    have step : Exec w B (.seq (compile e 3 0 4) (.seq (.emit 4) (.set 3 (.add 3 1))))
        v [a 4 == 1] b := .seq ha (.seq .emit .set)
    have arg (j : Fin n) : i+j.succ.val = i+1+j.val := by simp; omega
    rw [List.ofFn_succ]
    simp only [arg,Fin.val_zero,Nat.add_zero,←ea]
    exact ⟨u,.more (by omega) step hu⟩

def program (p : Writer) : Cmd :=
  .seq (.set 1 (.lit 1))
    (.seq (compile p.length 0 0 2) (.seq (.set 3 (.lit 0)) (stream p.bit)))

/-- A program chosen once from the two expressions implements the entire
writer for every input and every positive register limit. -/
theorem program_exec (p : Writer) (w : List Bool) (hB : 1 ≤ B) :
    ∃ v, Exec w B (program p) (fun _ => 0) (p.output w B) v := by
  let a := put (fun _ => 0) 1 (Val.eval w B (fun _ => 0) (.lit 1))
  have az : a 0 = 0 := rfl
  have ao : a 1 = 1 := Nat.min_eq_right hB
  obtain ⟨b,hb,kb,eb⟩ := correct w B p.length 0 0 2 a (by decide) (by decide) (by decide) az ao
  rw [az] at eb
  let c := put b 3 (Val.eval w B b (.lit 0))
  have kc : Keep 3 b c := saved _ (by omega)
  have cz := (kc 0 (by decide)).trans ((kb 0 (by decide)).trans az)
  have co := (kc 1 (by decide)).trans ((kb 1 (by decide)).trans ao)
  have len := (kc 2 (by decide)).trans eb
  have pos : c 3 = 0 := by simp [c,put,Val.eval]
  have bound := p.length.bounded w hB (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨u,hu⟩ := stream_exec (B := B) w p.bit _ 0 c cz co
    (len.trans (Nat.zero_add _).symm) pos (by rw [Nat.zero_add]; exact bound)
  simp only [Nat.zero_add] at hu
  exact ⟨u,.seq .set (.seq hb (.seq .set hu))⟩

end Compiler

theorem writer (p : Writer) (c : Nat) :
    ∃ P : Cmd, ∀ w : List Bool, let B := (c+1)*(w.length+1)
      ∃ v, Exec w B P (fun _ => 0) (p.output w B) v :=
  ⟨Compiler.program p,fun w => Compiler.program_exec p w (Nat.mul_pos (by omega) (by omega))⟩

end Detector.TM
