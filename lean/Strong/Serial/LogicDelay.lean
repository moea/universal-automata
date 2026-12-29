import LogicState

/-! Slot timing of the serial gate circuit. A command at phase 8 enables
the next phase 3. A command at phase 4 skips one phase 5. In both cases
five consecutive samples determine the write pin one slot before release. -/
namespace CA.SerialLine.Logic
open Stream15.Serial
set_option maxHeartbeats 2000000

private def tally (short : Bool) (k : Nat) := (k+11-Stream15.Serial.offset short)/12

private def buffer (s : Circuit) (u : Nat → Bool) (n : Nat) (i : Fin 5) : Bool :=
  if i.val < n then write s u (n-1-i.val) else false

private theorem pushed (s : Circuit) (u : Nat → Bool) (n : Nat) :
    Chip.pipeNext (buffer s u n) (write s u n) = buffer s u (n+1) := by
  funext i
  unfold Chip.pipeNext buffer
  split
  · rename_i h
    simp [h]
  · simp only
    split
    · rw [if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg (by omega)]

private theorem listen_at (a : Chip) (c k : Nat) (short : Bool) (pos : 0 < k)
    (off : if short then c%12=8 else c%12=4) (time : a.timer.phase.val = (c+k)%12)
    (mode : a.short=short) (skip : a.skip=decide (k=1)) :
    a.listen = true ↔ k = Stream15.Serial.offset short + 12*tally short k := by
  cases short <;> simp [Chip.listen,mode,skip,time,tally,Stream15.Serial.offset] at off ⊢ <;> omega

private theorem release (a : Chip) (c k : Nat) (short : Bool) (s : Circuit) (u : Nat → Bool)
    (off : if short then c%12=8 else c%12=4) (time : a.timer.phase.val = (c+k)%12)
    (mode : a.short=short) (pipe : a.pipe = buffer s u (tally short k)) :
    a.ahead = delayed s u (Stream15.Serial.offset short) (k+1) := by
  unfold Chip.ahead delayed
  rw [mode,time,pipe,buffer]
  simp only [show (4 : Fin 5).val=4 by rfl]
  split
  · rename_i large
    by_cases due : Stream15.Serial.offset short+54 ≤ k+1 ∧
        (k+1-(Stream15.Serial.offset short+54))%12=0
    · rw [if_pos due]
      have idx : tally short k - 1 - 4 = (k+1-(Stream15.Serial.offset short+54))/12 := by
        unfold tally at *
        omega
      rw [idx]
      have phase : (if short then decide ((c+k)%12=8) else decide ((c+k)%12=10)) = true := by
        cases short <;> simp [Stream15.Serial.offset] at off due ⊢ <;> omega
      rw [phase,Bool.and_true]
    · rw [if_neg due]
      have phase : (if short then decide ((c+k)%12=8) else decide ((c+k)%12=10)) = false := by
        cases short <;> simp [tally,Stream15.Serial.offset] at off large due ⊢ <;> omega
      rw [phase,Bool.and_false]
  · rename_i small
    rw [Bool.false_and,if_neg (by unfold tally at small; omega)]

/-- Within an active round, the data and pipe change only at reply samples.
The input relation can ignore stale data latches. The physical pin is one
slot early because its last route ends in the following clock period. -/
theorem interval (Rep : Data → Circuit → Prop)
    (consume : ∀ (t : Data) (s : Circuit) (b : Bool), Rep t s →
      Rep (t.sample b) (step s b).1 ∧ t.sent = (step s b).2)
    (a : Nat → Chip) (c h : Nat) (short : Bool) (v u : Nat → Bool) (s : Circuit)
    (positive : 0<h) (off : if short then c%12=8 else c%12=4)
    (samples : ∀ i, u i = !(v (c+Stream15.Serial.offset short+12*i)))
    (time : ∀ q, (a q).timer.phase.val=q%12)
    (init : Rep (a (c+1)).data s)
    (arm : (a (c+1)).short=short ∧ (a (c+1)).skip=true ∧ (a (c+1)).pipe=fun _ => false)
    (step : ∀ k, 0<k → k<h → a (c+k+1) = { (a (c+k)).work none (!(v (c+k))) with
      timer := (a (c+k+1)).timer }) :
    (∀ k, 0<k → k≤h → Rep (a (c+k)).data (drive s u ((k+11-Stream15.Serial.offset short)/12))) ∧
    (∀ k, 0<k → k<h → (a (c+k)).ahead = delayed s u (Stream15.Serial.offset short) (k+1)) ∧
    (∀ n, (∀ j, n ≤ j → write s u j = false) → n+5 ≤ (h+11-Stream15.Serial.offset short)/12 →
      (a (c+h)).pipe = fun _ => false) := by
  have inv (k : Nat) (pos : 0<k) (le : k≤h) :
      Rep (a (c+k)).data (drive s u (tally short k)) ∧
      (a (c+k)).short = short ∧ (a (c+k)).skip = decide (k=1) ∧
      (a (c+k)).pipe = buffer s u (tally short k) := by
    induction k with
    | zero => contradiction
    | succ k ih =>
      by_cases z : k=0
      · subst k
        rw [show tally short (0+1) = 0 by cases short <;> rfl,drive]
        refine ⟨init,arm.1,arm.2.1,arm.2.2.trans ?_⟩
        funext i
        simp [buffer]
      obtain ⟨core,mode,skip,pipe⟩ := ih (by omega) (by omega)
      have phase := listen_at _ c k short (by omega) off (time _) mode skip
      rw [←Nat.add_assoc,step k (by omega) (by omega)]
      have nextSkip : false = decide (k+1=1) := by simp [z]
      cases live : (a (c+k)).listen with
      | true =>
        have now := phase.mp live
        have inc : tally short (k+1) = tally short k + 1 := by unfold tally at *; omega
        have read : (!(v (c+k))) = u (tally short k) := by rw [samples,Nat.add_assoc,←now]
        have pulse := consume _ _ (u (tally short k)) core
        simp only [Chip.work, live, ite_true, inc, drive, read, pipe, pulse.2]
        exact ⟨pulse.1,mode,nextSkip,pushed _ _ _⟩
      | false =>
        have early := mt phase.mpr (by rw [live]; decide)
        have same : tally short (k+1) = tally short k := by unfold tally at *; omega
        simp only [Chip.work, live, Bool.false_eq_true, ite_false, same]
        exact ⟨core,mode,nextSkip,pipe⟩
  refine ⟨fun k pos le => (inv k pos le).1,?_,?_⟩
  · intro k pos lt
    obtain ⟨_,mode,_,pipe⟩ := inv k pos (by omega)
    exact release _ _ _ _ _ _ off (time _) mode pipe
  · intro n quiet enough
    rw [(inv h positive (Nat.le_refl _)).2.2.2]
    funext i
    unfold buffer tally
    split
    · exact quiet _ (by omega)
    · rfl

/-- After the last output triple there are at least five more samples.
These remove the preceding contents of the write register. -/
theorem room (x : Stream15.Frame) (m n : Nat)
    (big : 8*(126+24*x.row.length)+1 ≤ 2^m) :
    gap n+3*(x.row.length+2*n)+12+5 ≤ (edge m n+11-SerialLine.offset (edge m n))/12 := by
  have h := margin big n
  unfold SerialLine.offset gap edge
  split <;> omega

#print axioms interval
#print axioms room
end CA.SerialLine.Logic
