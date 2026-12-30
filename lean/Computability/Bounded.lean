import Computability.Raw

/-! # Bounding the search for a structured machine description

In every valid string each table row and each tape bit uses at least one
bit. All state indices are smaller than the number of rows. Thus the
string length bounds every list and every number in a representative.
The enumeration below is for proving primitive recursiveness only. -/
namespace CA.Effective.Raw
open Primrec Rule54Lean Weak.InstanceBinary

variable {α β : Type}

private def cross (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (x,·)

private theorem cross_prim [Primcodable α] [Primcodable β] :
    Primrec₂ (@cross α β) :=
  to₂ (list_flatMap (g := fun (z : List α × List β) x => z.2.map (x,·)) fst
    (to₂ (list_map (snd.comp fst) (to₂ ((snd.comp fst).pair snd)))))

private theorem in_cross {xs : List α} {ys : List β} {a : α} {b : β}
    (ha : a ∈ xs) (hb : b ∈ ys) : (a,b) ∈ cross xs ys :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

private def words (A : List α) (k : ℕ) : List (List α) :=
  Nat.rec (motive := fun _ => List (List α)) [[]]
    (fun _ shorter => [] :: (cross A shorter).map (fun u => u.1 :: u.2)) k

private theorem words_prim [Primcodable α] : Primrec₂ (@words α) :=
  nat_rec (g := fun A v => [] :: (cross A v.2).map fun u => u.1 :: u.2)
    (const [[]]) <| to₂ <| list_cons.comp (const [])
      (list_map (cross_prim.comp fst (snd.comp snd))
        (to₂ (list_cons.comp (fst.comp snd) (snd.comp snd))))

private theorem in_words {A xs : List α} {k : ℕ}
    (h : xs.length ≤ k) (ha : ∀ a ∈ xs, a ∈ A) : xs ∈ words A k := by
  induction k generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact .head _
  | succ k ih =>
    cases xs with
    | nil => exact .head _
    | cons x xs =>
      apply List.mem_cons_of_mem
      have hxs : xs ∈ words A k := ih (by simpa using h)
        (fun _ hm => ha _ (List.mem_cons_of_mem _ hm))
      exact List.mem_map.mpr ⟨(x,xs),in_cross (ha _ (.head _)) hxs,rfl⟩

private def signs := [false,true]

private theorem in_signs (b : Bool) : b ∈ signs := by cases b <;> simp [signs]

private def instructions (n : ℕ) : List Entry :=
  none :: (cross signs (cross signs (List.range n))).map some

private theorem instructions_prim : Primrec instructions :=
  list_cons.comp (const none) (list_map
    (cross_prim.comp (const signs) (cross_prim.comp (const signs) list_range))
    (to₂ (option_some.comp snd)))

def candidates (n : ℕ) : List Input :=
  let r := cross (instructions n) (instructions n)
  let b := words signs n
  cross (cross r (words r n)) (cross (List.range n) (cross b (cross signs b)))

theorem candidates_prim : Primrec candidates := by
  have r := cross_prim.comp instructions_prim instructions_prim
  have b := words_prim.comp (const signs) Primrec.id
  exact cross_prim.comp (cross_prim.comp r (words_prim.comp r Primrec.id))
    (cross_prim.comp list_range (cross_prim.comp b (cross_prim.comp (const signs) b)))

private theorem rows_bound {m k : ℕ}
    (f : Fin k → Bool → Option (Tag.Move (Fin m))) : k ≤ (rows f).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hi := ih (fun i => f i.succ)
    have he : 0 < (Weak.InstanceBinary.entry (f 0 false)).length := by
      cases f 0 false <;> simp [Weak.InstanceBinary.entry]
    rw [rows, List.length_append, List.length_append]
    omega

private theorem in_instructions {m n : ℕ} (h : m ≤ n)
    (a : Option (Tag.Move (Fin m))) : rawEntry a ∈ instructions n := by
  cases a with
  | none => exact .head _
  | some a =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,in_cross (in_signs _) (in_cross (in_signs _)
        (List.mem_range.mpr (a.next.isLt.trans_le h))),rfl⟩)

theorem represent_mem (z : Weak.Instance) : represent z ∈ candidates (encode z).length := by
  let n := (encode z).length
  have bounds : z.n ≤ n ∧ z.tape.left.length ≤ n ∧ z.tape.right.length ≤ n := by
    have := rows_bound z.machine
    simp only [n,encode,listed,header,List.length_append]
    omega
  let alphabet := cross (instructions n) (instructions n)
  have good : ∀ a ∈ table (represent z).1, a ∈ alphabet := by
    rw [table_represent]
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact in_cross (in_instructions bounds.1 _) (in_instructions bounds.1 _)
  have len : (represent z).1.2.length ≤ n := by
    have h := count_represent z
    unfold count at h
    omega
  have row := in_cross (good _ (.head _)) (in_words len
    (fun a ha => good a (List.mem_cons_of_mem _ ha)))
  exact in_cross row (in_cross (List.mem_range.mpr (z.state.isLt.trans_le bounds.1))
    (in_cross (in_words bounds.2.1 (fun a _ => in_signs a))
      (in_cross (in_signs _) (in_words bounds.2.2 (fun a _ => in_signs a)))))

end CA.Effective.Raw
