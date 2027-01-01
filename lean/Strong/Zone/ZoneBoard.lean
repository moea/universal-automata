import ZoneLogicLatch
import ZoneLoader
import GateRow

/-! The installed circuit. Its registers are those of the device in every
    slot, every station has the inputs and outputs of the circuit, and the
    six wires at its boundary carry the prescribed streams. -/
namespace CA.ZoneLine.Logic
open CA.Echo.Zone
open CA.Echo.Port
open CA.ZoneLoader (enable startWrites start_writes)
open Gate.Node hiding S
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

section
variable (first load reply : Nat → Bool)

/-- From empty registers, the circuit holds the packed state of the device. -/
theorem packed_state (e : Nat) (h : ∀ q, first q = decide (q = e)) (q : Nat) :
    state first load reply q = packed (runDev {} e reply q) := by
  induction q with
  | zero => rw [state,runDev]; apply Bits.ext <;> decide +kernel
  | succ q ih =>
    rw [state,ih,runDev,←h q]
    exact latched _ _ _ _

end

/-- The 50 register wires are exactly the stored bits. Reading them
recovers the state, and every assignment is represented. -/
theorem register_count :
    ∃ install : (Fin 50 → Bool) → Bits,
      (∀ b : Bus, install (fun j => pin b (j.val+2)) = b.r) ∧
      ∀ (w : Fin 50 → Bool) (f l v : Bool) (j : Fin 50),
        pin ⟨install w,f,l,v⟩ (j.val+2) = w j := by
  refine ⟨fun w => ⟨w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10,w 11,w 12,
    w 13,w 14,w 15,w 16,w 17,w 18,w 19,w 20,w 21,w 22,w 23,w 24,w 25,w 26,
    w 27,w 28,w 29,w 30,w 31,w 32,w 33,w 34,w 35,w 36,w 37,w 38,w 39,w 40,
    w 41,w 42,w 43,w 44,w 45,w 46,w 47,w 48,w 49⟩,
    fun _ => rfl,?_⟩
  intro w f l v
  iterate 50 refine Fin.cases rfl ?_
  exact fun i => Fin.elim0 i

variable (x : Stream15.Frame) (a0 : Nat)

/-- The wires of the installed circuit: one enable pulse, the start writes
of the next slot, and the replies of the port to the prescribed stream. -/
noncomputable def signals : Streams :=
  wires (fun q => decide (q = enable a0)) (fun q => startWrites x a0 (q+1)) (rd x a0)

theorem register_at (i : Nat) (lo : 2 ≤ i) (hi : i < 52) :
    signals x a0 i 0 = false ∧
    ∀ q, signals x a0 i (q+1) = signals x a0 (Row.driver i) q := by
  have h := registers (fun q => decide (q = enable a0)) (fun q => startWrites x a0 (q+1)) (rd x a0)
    ⟨(i-2)%50, Nat.mod_lt _ (by decide)⟩
  have e : (⟨(i-2)%50,Nat.mod_lt _ (by decide)⟩ : Fin 50).val+2=i := by
    change (i-2)%50+2=i
    omega
  rw [e] at h
  exact h

noncomputable def board : Row.Run where
  s := signals x a0
  zero q := (constants _ _ _ q).1
  one q := (constants _ _ _ q).2
  start i lo hi := (register_at x a0 i lo hi).1
  tick q i lo hi := (register_at x a0 i lo hi).2 q
  gates q i lo hi := by
    have h := gates (fun q => decide (q = enable a0)) (fun q => startWrites x a0 (q+1)) (rd x a0)
      ⟨(i-55)%729,Nat.mod_lt _ (by decide)⟩ q
    have e : (⟨(i-55)%729,Nat.mod_lt _ (by decide)⟩ : Fin 729).val+55=i := by
      change (i-55)%729+55=i
      omega
    rw [e] at h
    exact h

theorem enable_slot : E0 a0-1 = enable a0 := by
  unfold E0 enable J0; omega

/-- The six signals crossing the installation boundary in source slot q.
Commands on pins 53, 782 and 783 arrive one slot later. -/
structure PinsAt (s : Nat → Nat → Bool) (q : Nat) : Prop where
  enableWire : s 52 q = decide (q = enable a0)
  inputWire : s 53 q = startWrites x a0 (q+1)
  replyWire : s 54 q = reply (wr x a0) qry q
  probeWire : s 783 q = qry (q+1)
  haltWire : s 415 q = aout (s0 x a0) (E0 a0-1) (rd x a0) q
  writeWire : s 782 q = wr x a0 (q+1)

/-- **The circuit closes the loop.** For an input frame with state zero and
scanned bit zero and a first zone divisible by three, all registers start
empty and every boundary wire carries the stream that the zone theorem
prescribes. -/
theorem pins (h8 : 8 ≤ a0) (fit : 8192*(x.row.length+2) ≤ dly (J0 a0)) (pos : 0 < x.row.length)
    (h3 : a0 % 3 = 0) (st : x.state = 0) (sc : x.bit = false) (q : Nat) :
    PinsAt x a0 (signals x a0) q := by
  have same : trace (fun q => decide (q = enable a0)) (fun q => startWrites x a0 (q+1)) (rd x a0) q =
      bus (S x a0 q) (decide (q = enable a0)) (startWrites x a0 (q+1)) (rd x a0 q) := by
    unfold trace ports bus S
    rw [packed_state _ _ _ (enable a0) (fun _ => rfl),s0_empty x a0 h3 st sc,enable_slot]
  obtain ⟨o1,o2,o3⟩ := outputs
    (trace (fun q => decide (q = enable a0)) (fun q => startWrites x a0 (q+1)) (rd x a0) q)
  obtain ⟨c1,c2,c3⟩ := outs (S x a0 q) (decide (q = enable a0)) (startWrites x a0 (q+1)) (rd x a0 q)
  have next : (S x a0 q).next (decide (q = enable a0)) (rd x a0 q) = S x a0 (q+1) := by
    rw [←enable_slot]; rfl
  rw [same] at o1 o2 o3
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · refine (congrArg (pin · 783) same).trans (o3.trans (c3.trans ?_))
    rw [next]
    exact query_pin x a0 (q+1)
  · refine (congrArg (pin · 415) same).trans (o1.trans (c1.trans ?_))
    rw [←enable_slot]; rfl
  · refine (congrArg (pin · 782) same).trans (o2.trans (c2.trans ?_))
    have fb := feedback x a0 h8 fit pos (q+1)
    have dec : wout (s0 x a0) (E0 a0-1) (rd x a0) (q+1) = (S x a0 q).decision := rfl
    rw [dec,←start_writes x a0 (q+1) (by omega)] at fb
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true]
    exact fb

#print axioms packed_state
#print axioms register_count
#print axioms board
#print axioms pins
end CA.ZoneLine.Logic
