import LogspaceExecution

/-! Control labels are drawn from a finite set fixed by the writer.
Every frame at every prefix of an execution is representable by a
nine-way opcode, a label index, and three bounded registers. -/
namespace Detector.Loader.Execution

variable {B D : Nat} {w out rest : List Bool} {a b c : State B} {p : Writer}

def subterms : Expr → List Expr
  | e@(.read u) | e@(.table _ u) | e@(.round u) => e :: subterms u
  | e@(.add u v) | e@(.sub u v) | e@(.band u v) | e@(.call u v) | e@(.sum u v)
  | e@(.parity u v) => e :: (subterms u ++ subterms v)
  | e@(.ifLt u v t f) => e :: (subterms u ++ subterms v ++ subterms t ++ subterms f)
  | e => [e]

def catalogue (p : Writer) := subterms p.length ++ subterms p.bit

def Frame.tag : Frame B → Expr
  | .run e _ _ | .next e _ _ | .join e _ _ _ | .loop _ e _ _ | .back _ e _ _ _
  | .send e _ | .put e _ _ => e

/-- Closed under descent into the expression of any live frame. -/
private def closed (p : Writer) (s : List (Frame B)) : Prop :=
  ∀ f ∈ s, subterms f.tag ⊆ catalogue p

private theorem cons (f : Frame B) (s : List (Frame B)) :
    closed p (f::s) ↔ subterms f.tag ⊆ catalogue p ∧ closed p s := by
  simp only [closed,List.forall_mem_cons]

private theorem start (p : Writer) (B : Nat) : closed p (initial p B).1 := by
  simp [initial,closed,Frame.tag,catalogue]

private theorem step (w : List Bool) (a : State B) (h : closed p a.1) :
    closed p (tick w a).1.1 := by
  rcases a with ⟨_|⟨f,s⟩,r⟩
  · exact h
  simp only [cons] at h
  cases f with
  | run e _ _ | next e _ _ | join e _ _ _ =>
    cases e <;>
      simp only [tick,cons,Frame.tag,subterms,List.cons_subset,List.append_subset] at h ⊢ <;>
      grind
  | loop | back | send | put =>
    simp only [tick,cons,Frame.tag] at h ⊢ <;>
      grind [cons,Frame.tag]

private theorem Trace.preserves (h : Trace w B D a out b) (c : closed p a.1) : closed p b.1 := by
  induction h with
  | one _ ht =>
    have e := step w _ c
    rw [ht] at e
    exact e
  | trans _ _ ih ig => exact ig (ih c)

private theorem labels {s : List (Frame B)} (h : closed p s) :
    ∀ f ∈ s, f.tag ∈ catalogue p := by
  intro f hf
  apply h f hf
  cases f.tag <;> simp [subterms]

theorem Trace.control (h : Trace w B D (initial p B) out a) :
    ∀ f ∈ a.1, f.tag ∈ catalogue p :=
  labels (h.preserves (start _ _))

abbrev FrameCode (p : Writer) (B : Nat) :=
  Fin 9 × Fin (catalogue p).length × Reg B × Reg B × Reg B

def decode (p : Writer) (code : FrameCode p B) : Frame B :=
  let (op,i,x,y,z) := code
  let e := (catalogue p).get i
  match op.val with
  | 0 => .run e x y
  | 1 => .next e x y
  | 2 => .join e x y z
  | 3 => .loop false e x y
  | 4 => .loop true e x y
  | 5 => .back false e x y z
  | 6 => .back true e x y z
  | 7 => .send e x
  | _ => .put e x y

private theorem encode (f : Frame B) (h : f.tag ∈ catalogue p) :
    ∃ code : FrameCode p B, decode p code = f := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp h
  cases f with
  | run _ x y => exact ⟨(0,i,x,y,0),congrArg (fun t => Frame.run t x y) e⟩
  | next _ x y => exact ⟨(1,i,x,y,0),congrArg (fun t => Frame.next t x y) e⟩
  | join _ x y z => exact ⟨(2,i,x,y,z),congrArg (fun t => Frame.join t x y z) e⟩
  | loop b _ x y =>
    cases b
    · exact ⟨(3,i,x,y,0),congrArg (fun t => Frame.loop false t x y) e⟩
    · exact ⟨(4,i,x,y,0),congrArg (fun t => Frame.loop true t x y) e⟩
  | back b _ x y z =>
    cases b
    · exact ⟨(5,i,x,y,z),congrArg (fun t => Frame.back false t x y z) e⟩
    · exact ⟨(6,i,x,y,z),congrArg (fun t => Frame.back true t x y z) e⟩
  | send _ x => exact ⟨(7,i,x,0,0),congrArg (fun t => Frame.send t x) e⟩
  | put _ x y => exact ⟨(8,i,x,y,0),congrArg (fun t => Frame.put t x y) e⟩

theorem Trace.encodable (h : Trace w B D (initial p B) out a) :
    ∀ f ∈ a.1, ∃ code : FrameCode p B, decode p code = f :=
  fun f hf => encode f (h.control f hf)

private theorem encodeStack (s : List (Frame B)) (h : ∀ f ∈ s, f.tag ∈ catalogue p) :
    ∃ codes : List (FrameCode p B), codes.map (decode p) = s := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons f s ih =>
    obtain ⟨code,hc⟩ := encode f (h f (by simp))
    obtain ⟨codes,hs⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    exact ⟨code::codes,by rw [List.map_cons,hc,hs]⟩

theorem Trace.source_bound (h : Trace w B D a out b) : a.1.length ≤ D := by
  induction h with
  | one h _ => exact h
  | trans _ _ ih _ => exact ih

/-- Encode the stack in one fixed format throughout the execution. -/
theorem storage (before : a = initial p B ∨ Trace w B D (initial p B) out a)
    (bound : a.1.length ≤ D) :
    ∃ codes : List (FrameCode p B), codes.length ≤ D ∧ codes.map (decode p) = a.1 := by
  have live : ∀ f ∈ a.1, f.tag ∈ catalogue p := by
    rcases before with rfl|h
    · exact labels (start _ _)
    · exact h.control
  obtain ⟨codes,e⟩ := encodeStack _ live
  refine ⟨codes,?_,e⟩
  rw [←List.length_map (decode p),e]
  exact bound

/-- The continuation certifies that this is a proper prefix, so the stack
budget is checked at the next step. Also allow the initial and empty stacks. -/
theorem storage_of_segments (before : a = initial p B ∨ Trace w B D (initial p B) out a)
    (after : a.1 = [] ∨ Trace w B D a rest c) :
    ∃ codes : List (FrameCode p B), codes.length ≤ D ∧ codes.map (decode p) = a.1 := by
  apply storage before
  rcases after with empty|h
  · rw [empty]; exact Nat.zero_le _
  · exact h.source_bound

/-- A state reached at any point, including the start and the end. -/
def Live (p : Writer) (w : List Bool) (B : Nat) (a : State B) : Prop :=
  a = initial p B ∨ ∃ out, Trace w B (frames p) (initial p B) out a

private def advance (w : List Bool) : Nat → State B → State B
  | 0, a => a
  | k+1, a => advance w k (tick w a).1

private def safe (w : List Bool) (D : Nat) (a : State B) :=
  ∀ k, (advance w k a).1.length ≤ D

private theorem Trace.safe_iff (h : Trace w B D a out b) : safe w D a ↔ safe w D b := by
  induction h with
  | one bound ht =>
    constructor
    · intro h k
      simpa only [advance,ht] using h (k+1)
    · intro h k
      cases k with
      | zero => exact bound
      | succ k => simpa only [advance,ht] using h k
  | trans _ _ ih ig => exact ih.trans ig

/-- A complete execution certifies the bound on all prefixes, since
the transition is deterministic and the terminal state is stationary. -/
theorem live_bound (hB : 1 ≤ B) (h : Live p w B a) : a.1.length ≤ frames p := by
  obtain ⟨r,done⟩ := writes p w hB
  have init : safe w (frames p) (initial p B) := by
    apply done.safe_iff.mpr
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact ih
  rcases h with rfl|⟨out,h⟩
  · exact init 0
  · exact (h.safe_iff.mp init) 0

end Detector.Loader.Execution
