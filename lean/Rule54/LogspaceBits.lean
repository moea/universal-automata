import LogspaceControl

/-!
Pack an entire live configuration, including its control labels, in a
binary word. The read-only input and the already printed transcript are
external to the machine state. A natural below `2^k` represents k bits,
including leading zeroes.
-/
namespace Detector.Loader.Execution

/-- A partial decoder. Invalid codes may decode arbitrarily. -/
private structure Packing (α : Type) (k : Nat) where
  read : Nat → Option α
  fits : ∀ a : α, ∃ n < 2^k, read n = some a

private theorem pack_bound {k l a b : Nat} (ha : a < 2^k) (hb : b < 2^l) :
    a + 2^k * b < 2^(k+l) := by
  have h := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt hb)
  rw [Nat.mul_succ] at h
  rw [Nat.pow_add]
  omega

private theorem unpack {k a : Nat} (ha : a < 2^k) (b : Nat) :
    (a + 2^k*b) / 2^k = b ∧ (a + 2^k*b) % 2^k = a :=
  (Nat.div_mod_unique (Nat.two_pow_pos k)).mpr ⟨rfl,ha⟩

private def field (k n : Nat) (h : n ≤ 2^k) : Packing (Fin n) k where
  read a := if ha : a < n then some ⟨a,ha⟩ else none
  fits a := ⟨a.val,Nat.lt_of_lt_of_le a.isLt h,by simp [a.isLt]⟩

private def Packing.prod {α β : Type} {k l : Nat} (p : Packing α k) (q : Packing β l) :
    Packing (α × β) (k+l) where
  read n := do
    let a ← p.read (n % 2^k)
    let b ← q.read (n / 2^k)
    return (a,b)
  fits x := by
    obtain ⟨a,ha,ea⟩ := p.fits x.1
    obtain ⟨b,hb,eb⟩ := q.fits x.2
    obtain ⟨eq,er⟩ := unpack ha b
    exact ⟨_,pack_bound ha hb,by simp [eq,er,ea,eb]⟩

/-- Store the stack in at most D records. Code zero marks an empty stack.
A nonempty list uses one extra bit per record to reserve this code. -/
private def Packing.stack {α : Type} {k : Nat} (p : Packing α k) :
    Nat → Nat → Option (List α)
  | 0, _ => some []
  | _+1, 0 => some []
  | d+1, n+1 => do
    let a ← p.read (n % 2^k)
    let s ← Packing.stack p d (n / 2^k)
    return a :: s

private theorem Packing.stack_fits {α : Type} {k : Nat} (p : Packing α k)
    (D : Nat) (s : List α) (hs : s.length ≤ D) :
    ∃ n < 2^((k+1)*D), p.stack D n = some s := by
  induction s generalizing D with
  | nil => exact ⟨0,Nat.two_pow_pos _,by cases D <;> rfl⟩
  | cons a s ih =>
    cases D with
    | zero => simp at hs
    | succ d =>
      obtain ⟨u,hu,eu⟩ := p.fits a
      obtain ⟨v,hv,ev⟩ := ih d (by simpa using hs)
      obtain ⟨eq,er⟩ := unpack hu v
      refine ⟨u + 2^k*v + 1,?_,by simp [stack,eq,er,eu,ev]⟩
      rw [Nat.mul_succ,Nat.add_comm ((k+1)*d),Nat.add_right_comm k 1,Nat.pow_succ]
      have := pack_bound hu hv
      omega

/-- All storage fields use a common width. The coefficient depends only
on the finite program and the linear register limit. -/
private def scale (p : Writer) (c : Nat) :=
  max 4 (max ((catalogue p).length.log2+1) ((c+2).log2+2))

private theorem field_sizes (p : Writer) (c n : Nat) :
    let k := scale p c * ((n+1).log2+1)
    9 ≤ 2^k ∧ (catalogue p).length ≤ 2^k ∧ (c+1)*(n+1)+1 ≤ 2^k := by
  intro k
  have lo : scale p c ≤ k := by unfold k; rw [Nat.mul_succ]; omega
  have h1 : 4 ≤ k := Nat.le_trans (Nat.le_max_left _ _) lo
  have h2 : (catalogue p).length.log2+1 ≤ k := by unfold scale at lo; omega
  have h3 : ((c+2).log2+1) + ((n+1).log2+1) ≤ k := by
    have hs : (c+2).log2 + 2 ≤ scale p c := by unfold scale; omega
    have p1 := Nat.mul_le_mul_right ((n+1).log2+1) hs
    rw [Nat.succ_mul,Nat.mul_succ] at p1
    unfold k
    omega
  refine ⟨Nat.le_trans (show 9 ≤ 2^4 by decide) (Nat.pow_le_pow_right (by decide) h1),
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) h2),?_⟩
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) h3)
  rw [Nat.pow_add]
  have a : c+2 ≤ 2^((c+2).log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have b : n+1 ≤ 2^((n+1).log2+1) := Nat.le_of_lt Nat.lt_log2_self
  refine Nat.le_trans ?_ (Nat.mul_le_mul a b)
  rw [Nat.succ_mul (c+1)]
  omega

private def recordBits (k : Nat) := k+(k+(k+(k+k)))

private def records (p : Writer) (B k : Nat) (h : 9 ≤ 2^k)
    (j : (catalogue p).length ≤ 2^k) (r : B+1 ≤ 2^k) : Packing (FrameCode p B) (recordBits k) :=
  let op := field k 9 h
  let label := field k (catalogue p).length j
  let cell := field k (B+1) r
  op.prod (label.prod (cell.prod (cell.prod cell)))

/-- One result register and a fixed stack of five-field records. -/
def spaceFactor (p : Writer) (c : Nat) :=
  let z := scale p c
  z + (recordBits z + 1) * frames p

private theorem bits_fit (p : Writer) (c n : Nat) :
    let l := (n+1).log2+1
    let k := scale p c * l
    k + (recordBits k + 1) * frames p ≤ spaceFactor p c * l := by
  intro l k
  dsimp only [spaceFactor]
  rw [Nat.add_mul (scale p c) _ l,Nat.mul_right_comm _ (frames p) l]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  unfold recordBits k
  simp only [Nat.add_mul,Nat.one_mul]
  unfold l
  omega

private def unpackState {p : Writer} {B k : Nat} (r : Packing (FrameCode p B) (recordBits k))
    (n : Nat) : Option (State B) := do
  let codes ← r.stack (frames p) (n / 2^k)
  return (codes.map (decode p), reg B (n % 2^k))

private theorem state_fits {p : Writer} {B k : Nat} (r : Packing (FrameCode p B) (recordBits k))
    {s : List (FrameCode p B)} (hs : s.length ≤ frames p) (v : Reg B) (hv : B+1 ≤ 2^k) :
    ∃ n < 2^(k + (recordBits k + 1)*frames p), unpackState r n = some (s.map (decode p),v) := by
  obtain ⟨a,ha,ea⟩ := r.stack_fits _ s hs
  have h := Nat.lt_of_lt_of_le v.isLt hv
  obtain ⟨eq,er⟩ := unpack h a
  have vr : reg B v.val = v := Fin.ext (val (fits v))
  exact ⟨_,pack_bound h ha,by simp [unpackState,eq,er,ea,vr]⟩

/-- The decoder uses the program, its fixed coefficient, and input length.
It has no access to the actual input bits or output history. -/
def readState (p : Writer) (c n : Nat)
    (code : Fin (2^(spaceFactor p c * ((n+1).log2+1)))) :
    Option (State ((c+1)*(n+1))) :=
  let h := field_sizes p c n
  unpackState (records p _ _ h.1 h.2.1 h.2.2) code.val

/-- Every reachable state, including the initial and terminal ones, has a
representation of the stated length, with the same decoder at every step. -/
theorem represented (p : Writer) (c : Nat) (w : List Bool)
    (a : State ((c+1)*(w.length+1))) (ha : Live p w _ a) :
    ∃ code, readState p c w.length code = some a := by
  have hB : 1 ≤ (c+1)*(w.length+1) := by rw [Nat.succ_mul]; omega
  have bound := live_bound hB ha
  obtain ⟨out,before⟩ : ∃ out, a = initial p _ ∨ Trace w _ (frames p) (initial p _) out a := by
    rcases ha with h|⟨out,h⟩
    · exact ⟨[],Or.inl h⟩
    · exact ⟨out,Or.inr h⟩
  obtain ⟨s,hs,es⟩ := storage before bound
  have h := field_sizes p c w.length
  obtain ⟨n,hn,e⟩ := state_fits (records p _ _ h.1 h.2.1 h.2.2) hs a.2 h.2.2
  have short := Nat.lt_of_lt_of_le hn
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (bits_fit p c w.length))
  rw [es] at e
  exact ⟨⟨n,short⟩,e⟩

/-- Injectivity on live states is an immediate consequence of decoding.
Choice here picks a code for the counting argument only. The machine
itself executes on the stack and registers. -/
theorem encoded_states (p : Writer) (c : Nat) :
    ∃ C : Nat, ∀ w : List Bool,
      let B := (c+1)*(w.length+1)
      ∃ encode : State B → Fin (2^(C*((w.length+1).log2+1))),
        ∀ a b, Live p w B a → Live p w B b → encode a = encode b → a = b := by
  refine ⟨spaceFactor p c,fun w => ?_⟩
  classical
  let B := (c+1)*(w.length+1)
  have enc (a : State B) : ∃ i, Live p w B a → readState p c w.length i = some a := by
    by_cases ha : Live p w B a
    · obtain ⟨i,e⟩ := represented p c w a ha
      exact ⟨i,fun _ => e⟩
    · exact ⟨⟨0,Nat.two_pow_pos _⟩,fun h => False.elim (ha h)⟩
  refine ⟨fun a => Classical.choose (enc a),fun a b ha hb e => ?_⟩
  have ea := Classical.choose_spec (enc a) ha
  have eb := Classical.choose_spec (enc b) hb
  dsimp only at e
  rw [e,eb] at ea
  exact (Option.some.inj ea).symm

#print axioms represented
#print axioms encoded_states
end Detector.Loader.Execution
