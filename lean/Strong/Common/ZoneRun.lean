import ZoneControl

/-! # The interpreter between two restarts

The interpreter samples once per period. After a restart its registers, its
two latches and its write decisions are given in closed form, through the
representation of `LogicCore`. -/
namespace CA.Echo.Zone
open CA.Echo.Port Stream15
open Rule54Lean Tag SourceMachine
open CA.SerialLine.Logic (Data Rep consume)

/-- The interpreter `k` slots after a restart with circuit `s`, when the
first sample is taken `off` slots after the restart. -/
structure Aligned (d : Data) (hold l2 : Bool) (s : Serial.Circuit) (u : Nat → Bool)
    (off k : Nat) : Prop where
  core : Rep d (Serial.drive s u ((k+383-off)/384))
  l1 : hold = (decide (1 ≤ (k+383-off)/384) && Serial.write s u ((k+383-off)/384-1))
  l2 : l2 = (decide (2 ≤ (k+383-off)/384) && Serial.write s u ((k+383-off)/384-2))

/-- Between two restarts the interpreter is aligned with the serial circuit. -/
theorem data_run (D : Nat → Data) (H L : Nat → Bool) (e : Nat → Bool) (c h rp off : Nat)
    (steps : ∀ k, 0 < k → k < h →
      D (c+k+1) = (if (c+k) % 384 = rp then (D (c+k)).sample (e (c+k)) else D (c+k)) ∧
      H (c+k+1) = (if (c+k) % 384 = rp then (D (c+k)).sent (e (c+k)) else H (c+k)) ∧
      L (c+k+1) = (if (c+k) % 384 = rp then H (c+k) else L (c+k)))
    (s : Serial.Circuit) (start : Rep (D (c+1)) s ∧ H (c+1) = false ∧ L (c+1) = false)
    (hoff : 0 < off ∧ off ≤ 384) (hrp : (c+off) % 384 = rp) :
    ∀ k, 0 < k → k ≤ h →
      Aligned (D (c+k)) (H (c+k)) (L (c+k)) s (fun i => e (c+off+384*i)) off k := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ le
    by_cases k0 : k = 0
    · subst k0
      have n0 : (0+1+383-off)/384 = 0 := by omega
      obtain ⟨a,b,c'⟩ := start
      exact ⟨by rw [n0]; exact a,by rw [n0,b]; rfl,by rw [n0,c']; rfl⟩
    · obtain ⟨core,l1,l2⟩ := ih (by omega) (by omega)
      obtain ⟨sd,sh,sl⟩ := steps k (by omega) (by omega)
      rw [←Nat.add_assoc,sd,sh,sl]
      by_cases rdp : (c+k) % 384 = rp
      · rw [if_pos rdp,if_pos rdp,if_pos rdp]
        have hk : k = off+384*((k-off)/384) := by omega
        have n0 : (k+383-off)/384 = (k-off)/384 := by omega
        have n1 : (k+1+383-off)/384 = (k-off)/384+1 := by omega
        have eu : e (c+k) = e (c+off+384*((k-off)/384)) := by
          congr 1; omega
        rw [n0] at core l1
        obtain ⟨cr,cs⟩ := consume _ _ (e (c+k)) core
        refine ⟨?_,?_,?_⟩
        · rw [n1]
          show Rep _ (Serial.step _ (e (c+off+384*((k-off)/384)))).1
          rw [←eu]; exact cr
        · rw [n1,cs,eu]
          simp [Serial.write]
        · rw [n1,l1]
          cases (k-off)/384 with
          | zero => rfl
          | succ m => simp
      · rw [if_neg rdp,if_neg rdp,if_neg rdp]
        have n1 : (k+1+383-off)/384 = (k+383-off)/384 := by omega
        exact ⟨by rw [n1]; exact core,by rw [n1]; exact l1,by rw [n1]; exact l2⟩

/-- The write decisions of the interpreter and its state when the word is
finished. The decision in slot `c+k` is for the slot after it. -/
theorem data_word (f y : Frame) (adv : advance f = some y) (ne : f.row ≠ [])
    (len2 : y.row.length = f.row.length+2) (u : Nat → Bool)
    (data : ∀ i < 3*f.row.length, u i = Serial.bit f.row i)
    (blank : u (3*f.row.length) = false)
    {d : Data} {hold l2 : Bool} {off k : Nat}
    (ok : Aligned d hold l2 (Serial.init f) u off k) (c wo wp : Nat)
    (hw : (c+wo) % 384 = wp+1) (wr : off+1538 ≤ wo ∧ wo ≤ off+1921) :
    ((decide ((c+k) % 384 = wp) && l2) = true ↔
      ∃ j, k+1 = wo+384*j ∧ Serial.bit y.row j = true) ∧
    (off+384*(3*f.row.length+11) ≤ k →
      Rep d (.done y.state y.bit) ∧ hold = false ∧ l2 = false) := by
  obtain ⟨core,l1,l2e⟩ := ok
  obtain ⟨dn,wt⟩ := Serial.round f y adv ne 0 u (fun i hi => by omega)
    (fun i hi => by rw [Nat.zero_add]; exact data i hi) (by rw [Nat.zero_add]; exact blank)
  constructor
  · rw [l2e,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,wt]
    constructor
    · rintro ⟨ph,n2,bt⟩
      split at bt
      · contradiction
      · have ix : (k+383-off)/384-2-(0+3) = (k+383-off)/384-5 := by omega
        rw [ix] at bt
        exact ⟨(k+383-off)/384-5,by omega,bt⟩
    · rintro ⟨j,hk,bt⟩
      have n : (k+383-off)/384 = j+5 := by omega
      have ix : (k+383-off)/384-2-(0+3) = j := by omega
      refine ⟨by omega,by omega,?_⟩
      rw [ix,if_neg (by omega)]
      exact bt
  · intro late
    have n : 3*f.row.length+11 ≤ (k+383-off)/384 := by omega
    refine ⟨by rw [← dn _ (show 0+3*f.row.length+9 ≤ (k+383-off)/384 by omega)]; exact core,?_,?_⟩
    · rw [l1,wt,if_neg (by omega),Serial.outside _ _ (by omega)]
      exact Bool.and_false _
    · rw [l2e,wt,if_neg (by omega),Serial.outside _ _ (by omega)]
      exact Bool.and_false _

/-- A finished interpreter stays finished and silent until it is restarted. -/
theorem done_step (d : Data) (q : State) (b e : Bool) (h : Rep d (.done q b)) :
    Rep (d.sample e) (.done q b) ∧ d.sent e = false := by
  have := consume d _ e h
  exact this

/-- At a restart a finished interpreter knows whether its frame has a move,
and if it has one it starts on that frame. -/
theorem live_iff (d : Data) (f : Frame) (h : Rep d (.done f.state f.bit)) :
    (live d = true ↔ (advance f).isSome = true) ∧
    (live d = true → Rep (relaunch d) (Serial.init f)) := by
  obtain ⟨hp,_⟩ := h
  have hq : d.q = f.state := by rw [hp]; rfl
  have hs : d.scan = f.bit := by rw [hp]; rfl
  constructor
  · unfold live advance
    rw [hq,hs]
    cases u15 f.state f.bit <;> simp
  · intro lv
    unfold live at lv
    rw [hq,hs] at lv
    unfold relaunch Serial.init Serial.boot
    rw [hq,hs]
    cases ins : u15 f.state f.bit with
    | none => rw [ins] at lv; contradiction
    | some z =>
      rw [hp]
      simp [Rep,CA.SerialLine.Logic.project,CA.SerialLine.Logic.rest,CA.SerialLine.Logic.legal,ins]

#print axioms data_run
#print axioms data_word
#print axioms live_iff
end CA.Echo.Zone
