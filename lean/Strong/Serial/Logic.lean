import LogicBoundary
import LogicRun

/-! End-to-end serial circuit equations. Every signal is indexed by the
    physical slot at its source. The two memory commands travel for one
    slot, whereas a halt is consumed in the slot that generates it. -/
namespace CA.SerialLine.Logic
open Stream15
open CA.Echo.Port
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

/-- The 27 register wires are exactly the stored bits. Reading them
recovers all state, and every assignment is represented independently
of the three current inputs. This counts the implementation registers,
separately from the compact encoding of abstract control. -/
theorem register_count :
    ∃ install : (Fin 27 → Bool) → Bits,
      (∀ b : Bus, install (fun j => pin b (j.val+2)) = b.r) ∧
      ∀ (w : Fin 27 → Bool) (f l v : Bool) (j : Fin 27),
        pin ⟨install w,f,l,v⟩ (j.val+2) = w j := by
  refine ⟨fun w => ⟨w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10,w 11,w 12,
    w 13,w 14,w 15,w 16,w 17,w 18,w 19,w 20,w 21,w 22,w 23,w 24,w 25,w 26⟩,
    fun _ => rfl,?_⟩
  intro w f l v
  iterate 27 refine Fin.cases rfl ?_
  exact fun i => Fin.elim0 i

private theorem pulse (r m : Nat) (x : Frame) (q : Nat) :
    (chip r m x q).timer.commandOut (reads r m x q) = cmd r m x q := by
  rw [timer]
  exact (Serial.timer _ _ _).2

private theorem step (r m : Nat) (x : Frame) (q : Nat) :
    chip r m x (q+1) = { (chip r m x q).work (cmd r m x q) (!(reads r m x q)) with
      timer := (chip r m x (q+1)).timer } := by
  rw [←pulse,chip]
  rfl

variable (r m : Nat) (x : Frame) (big : max 114 (36*x.row.length+49)+1 ≤ 2^m)
    (even : m%2=0) (hr : r ∈ [453,461])
include big even hr

private theorem waiting (q : Nat) (early : q < edge m 0) : cmd r m x q = none := by
  by_cases le : q ≤ enable m
  · unfold cmd Serial.command; rw [if_neg (by omega)]
  apply no_edge big even r hr (a:=m+1)
  · unfold enable at le; rw [Nat.pow_succ]; omega
  · rw [power,Nat.add_zero] at early; exact early

private theorem warmup (st : x.state = 0) (sc : x.bit = false) (q : Nat)
    (early : q ≤ edge m 0) : Ready (chip r m x q) (reg x 0) := by
  have off : quiet (chip r m x 0).data := by simp [quiet,chip]
  have init := idle (chip r m x) 0 (edge m 0) (reads r m x) (cmd r m x)
    rfl off (fun k h => Or.inl (waiting r m x big even hr _ (by omega)))
    (fun k _ => step r m x _) q early
  rw [Nat.zero_add] at init
  refine ⟨?_,init.2⟩
  rw [init.1]
  simp [reg,Board.running,frame,header,finish,chip,Rep,project,legal,rest,st,sc]

variable (pos : 0 < x.row.length)
include pos

private theorem sweep (n : Nat) (ok : Ready (chip r m x (edge m n)) (reg x n)) :
    Ready (chip r m x (edge m (n+1))) (reg x (n+1)) ∧
    ∀ k, 0<k → k+1<edge m n →
      (chip r m x (edge m n+k)).ahead = output r m x (edge m n+k+1) := by
  let c := edge m n
  let short := decide (c%12=8)
  have ph : c%12=4 ∨ c%12=8 := by
    unfold c; rw [phaseEdge big even]; split <;> simp
  have positive : 0<c := by unfold c; rw [power]; exact Nat.two_pow_pos _
  have off : if short then c%12=8 else c%12=4 := by
    unfold short; rcases ph with h|h <;> rw [h] <;> decide
  have align : Serial.offset short = SerialLine.offset c := by
    unfold short Serial.offset SerialLine.offset; rcases ph with ph|ph <;> rw [ph] <;> rfl
  have time (q : Nat) : (chip r m x q).timer.phase.val = q%12 := by
    rw [timer]
    exact (Serial.timer_state _ _).1
  have commands := tick big even r hr n
  have z := span (chip r m x) c short (reads r m x) (samples r m x n) (reg x n)
    positive off (fun i => by rw [align]; rfl) time ok
    (by rw [← show cmd r m x c = some short from commands.1]; exact step r m x _)
    (fun k lo hi => by rw [←commands.2 k lo hi]; exact step r m x _)
    ⟨_,(drained big even r hr pos n).2,by rw [align]; exact room x m n big⟩
  rw [align,(drained big even r hr pos n).1] at z
  constructor
  · rw [twice,show 2*edge m n=c+c by unfold c; omega]
    exact ⟨z.1,z.2.1⟩
  · intro k lo hi
    have block := SerialLine.block big even r hr n
    dsimp only at block
    rw [Nat.add_assoc,block.2 (k+1) hi,SerialLine.ready big even r hr pos]
    exact z.2.2 k lo (by unfold c; omega)

variable (st : x.state = 0) (sc : x.bit = false)
include st sc

private theorem prepared (n : Nat) : Ready (chip r m x (edge m n)) (reg x n) := by
  induction n with
  | zero => exact warmup r m x big even hr st sc _ (by omega)
  | succ n ih => exact (sweep r m x big even hr pos n ih).1

private theorem launched (q : Nat) :
    (chip r m x q).halt (reads r m x q) = signal r m x q := by
  have empty (h : cmd r m x q = none) :
      (chip r m x q).halt (reads r m x q) = signal r m x q := by
    simp [Chip.halt,pulse,h,signal,Serial.alarm]
  rcases Nat.lt_or_ge q (edge m 0) with early|late
  · exact empty (waiting r m x big even hr q early)
  obtain ⟨n,l,u⟩ := range m q late
  by_cases isEdge : q=edge m n
  · subst q
    rw [signal,←pulse]
    exact halt_ok _ _ (prepared r m x big even hr pos st sc n) _
      (SerialLine.ready big even r hr pos n) _
  rw [twice] at u
  apply empty
  have h := (tick big even r hr n).2 (q-edge m n) (by omega) (by omega)
  rwa [Nat.add_sub_of_le l] at h

private theorem written (q : Nat) :
    (chip r m x q).ahead = output r m x (q+1) := by
  rcases Nat.lt_or_ge (q+1) (edge m 0) with early|late
  · rw [((startup big even r hr).2 (q+1) early).1]
    exact no_ahead _ (warmup r m x big even hr st sc q (by omega)).2
  obtain ⟨n,l,u⟩ := range m (q+1) late
  have ok := prepared r m x big even hr pos st sc n
  by_cases initial : q+1=edge m n
  · rw [initial,output,Serial.pulse,(tick big even r hr n).1]
    have ph := phaseEdge big even n
    have time : (chip r m x q).timer.phase.val = q%12 := by
      rw [timer]; exact (Serial.timer_state _ _).1
    have residue : q%12=3 ∨ q%12=7 := by split at ph <;> omega
    rw [Chip.ahead,time,decide_eq_false (show ¬ q%12=8 by omega),
      decide_eq_false (show ¬ q%12=10 by omega)]
    simp
  rw [twice] at u
  by_cases first : q=edge m n
  · subst q
    rw [no_ahead _ ok.2]
    have z := SerialLine.block big even r hr n
    dsimp only at z
    rw [z.2 1 (by omega),Serial.delayed,if_neg (by omega)]
  have h := (sweep r m x big even hr pos n ok).2 (q-edge m n) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at h

theorem outputs (q : Nat) :
    wires r m x 29 q = decide (q=enable m) ∧
    wires r m x 30 q = inputWrites m x (q+1) ∧
    wires r m x 31 q = reply (writes m x) Together.query q ∧
    wires r m x 42 q = Together.query (q+1) ∧
    wires r m x 85 q = signal r m x q ∧
    wires r m x 345 q = writes m x (q+1) := by
  obtain ⟨a,b,c,d,e,f⟩ := pins r m x q
  rw [launched r m x big even hr pos st sc] at e
  rw [written r m x big even hr pos st sc,SerialLine.outputs big even r hr pos] at f
  refine ⟨a,b,c.trans ?_,d,e,f⟩
  cases q with
  | zero => rfl
  | succ q =>
    rw [if_neg (by omega)]
    exact sampledGap r hr 176 (by decide) (by decide) _ _
      (Together.safe big even (scheduled m x)) 0 (by decide) (by decide)
      (by decide) _ (by omega)

#print axioms register_count
#print axioms outputs
end CA.SerialLine.Logic
