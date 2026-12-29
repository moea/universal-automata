import LogicState

/-! With no pending command, the phase ring can continue to sample an
idle board without disturbing its data. On a stopped board commands
have the same effect. -/
namespace CA.SerialLine.Logic

def quiet (d : Data) : Prop :=
  d.seek=false ∧ d.run=false ∧ d.tail=false ∧ d.pad=false ∧
  d.left=false ∧ d.right=false

private theorem inert (d : Data) (b : Bool) (h : quiet d) :
    d.sample b = d ∧ d.sent b = false := by
  cases d
  simp only [quiet] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  simp [Data.sample,Data.sent]

theorem no_ahead (a : Chip) (h : a.hold = false) : a.ahead=false := by
  simp [Chip.ahead,h]

theorem idle (a : Nat → Chip) (c h : Nat) (v : Nat → Bool) (order : Nat → Option Bool)
    (empty : (a c).hold = false) (off : quiet (a c).data)
    (safe : ∀ k < h, order (c+k) = none ∨ (a c).data.stopped=true)
    (steps : ∀ k < h, a (c+k+1) = {(a (c+k)).work (order (c+k)) (!(v (c+k))) with
      timer := (a (c+k+1)).timer}) :
    ∀ k ≤ h, (a (c+k)).data = (a c).data ∧ (a (c+k)).hold = false := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨rfl,empty⟩
  | succ k ih =>
    intro le
    obtain ⟨data,hold⟩ := ih (by omega)
    rw [←Nat.add_assoc,steps k le]
    cases cmd : order (c+k) with
    | some short =>
      have stopped := (safe k le).resolve_left (by rw [cmd]; simp)
      simp [Chip.work,data,hold,Data.launch,stopped]
    | none =>
      obtain ⟨same,dark⟩ := inert _ (!(v (c+k))) off
      simp [Chip.work,data,hold,same,dark]

#print axioms no_ahead
#print axioms idle
end CA.SerialLine.Logic
