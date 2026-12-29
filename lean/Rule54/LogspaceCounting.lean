import Std

/-! Output length of a terminating deterministic transducer. For a fixed
input, a configuration records everything affecting the next transition.
The transcript is write-only, and a tick emits at most one bit. -/
namespace Detector.Transducer

variable {α : Type}

/-- A halt has no outgoing transition. A transition may be silent. -/
inductive Runs (tick : α → Option (α × Option Bool)) : α → List Bool → Prop
  | halt {a} : tick a = none → Runs tick a []
  | step {a b e out} :
      tick a = some (b,e) → Runs tick b out → Runs tick a (e.toList ++ out)

/-- Reachability from the initial configuration, including the initial
and terminal configurations. -/
inductive Reaches (tick : α → Option (α × Option Bool)) (a : α) : α → Prop
  | refl : Reaches tick a a
  | step {b c e} : Reaches tick a b → tick b = some (c,e) → Reaches tick a c

/-- Codes only have to distinguish configurations reachable on this input. -/
def Bounded (tick : α → Option (α × Option Bool)) (a : α) (N : Nat) : Prop :=
  ∃ encode : α → Fin N, ∀ x y, Reaches tick a x → Reaches tick a y → encode x = encode y → x = y

variable {tick : α → Option (α × Option Bool)} {a b c : α}
  {out out' : List Bool} {e : Option Bool} {N : Nat}

theorem Reaches.trans (h : Reaches tick a b) (g : Reaches tick b c) : Reaches tick a c := by
  induction g with
  | refl => exact h
  | step _ t ih => exact ih.step t

theorem Runs.after (run : Runs tick a out) (t : tick a = some (b,e)) :
    ∃ rest, Runs tick b rest ∧ out = e.toList ++ rest := by
  cases run with
  | halt h => simp [h] at t
  | step h r =>
    rw [h] at t
    cases t
    exact ⟨_,r,rfl⟩

theorem Runs.unique (run : Runs tick a out) (other : Runs tick a out') : out = out' := by
  induction run generalizing out' with
  | halt h =>
    cases other with
    | halt => rfl
    | step t _ => simp [h] at t
  | step t _ ih =>
    obtain ⟨_,r,rfl⟩ := other.after t
    rw [ih r]

theorem Runs.remaining (run : Runs tick a out) (reach : Reaches tick a b) :
    ∃ rest, Runs tick b rest ∧ rest.length ≤ out.length := by
  induction reach with
  | refl => exact ⟨out,run,Nat.le_refl _⟩
  | step _ t ih =>
    obtain ⟨_,r,h⟩ := ih
    obtain ⟨rest,r',rfl⟩ := r.after t
    rw [List.length_append] at h
    exact ⟨rest,r',by omega⟩

/-- Charge each bit to the configuration that emitted it. That configuration
cannot recur, since its uniquely determined remaining output would be too long.
The final configuration is still in the pool when execution halts. -/
private theorem Runs.count (run : Runs tick a out) (code : α → Nat)
    (inj : ∀ x y, Reaches tick a x → Reaches tick a y → code x = code y → x = y)
    (pool : List Nat) (mem : ∀ x, Reaches tick a x → code x ∈ pool) :
    out.length < pool.length := by
  induction run generalizing pool with
  | halt => exact List.length_pos_of_mem (mem _ .refl)
  | @step a b e tail t r ih =>
    have reach : Reaches tick a b := .step .refl t
    have inject : ∀ x y, Reaches tick b x → Reaches tick b y → code x = code y → x = y :=
      fun x y hx hy => inj x y (reach.trans hx) (reach.trans hy)
    cases e with
    | none => exact ih inject pool (fun x hx => mem x (reach.trans hx))
    | some bit =>
      have fresh (x) (hx : Reaches tick b x) : code x ≠ code a := by
        intro same
        have eq := inj x a (reach.trans hx) .refl same
        subst x
        obtain ⟨_,back,h⟩ := r.remaining hx
        rw [back.unique (.step t r)] at h
        simp at h
        omega
      have h := ih inject (pool.erase (code a)) (fun x hx =>
        (List.mem_erase_of_ne (fresh x hx)).mpr (mem x (reach.trans hx)))
      rw [List.length_erase_of_mem (mem a .refl)] at h
      change (bit :: tail).length < _
      rw [List.length_cons]
      omega

theorem Runs.length_lt (run : Runs tick a out) (bound : Bounded tick a N) :
    out.length < N := by
  obtain ⟨encode, inj⟩ := bound
  have h := run.count (fun x => (encode x).val)
    (fun x y hx hy he => inj x y hx hy (Fin.ext he))
    (List.range N) (fun x _ => List.mem_range.mpr (encode x).isLt)
  rwa [List.length_range] at h

theorem Runs.length_le (run : Runs tick a out) (bound : Bounded tick a N) :
    out.length ≤ N :=
  Nat.le_of_lt (run.length_lt bound)

end Detector.Transducer
