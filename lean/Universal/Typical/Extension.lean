import Universal.Typical.Trace

/-! From counts of records to counts of rules. A good orbit prescribes
distinct table entries. Assign all other entries arbitrarily. -/
namespace CA.Typical
open BlockLower

variable {q m : Nat}

private theorem no_constant (hq : 1024 ≤ q) {z : Trace q m} (good : ¬ Bad hq z)
    (i : Fin (m+1)) (a : Fin q) : frame hq z i ≠ fun _ => a := by
  cases i using Fin.cases with
  | zero => exact initial_nonconstant hq a
  | succ j => exact fun he => good (.inl ⟨j,a,by simpa [frame] using he⟩)

private theorem no_repeat (hq : 1024 ≤ q) {z : Trace q m} (good : ¬ Bad hq z)
    {i j : Fin (m+1)} (lt : i.val < j.val) {a b : Fin 5} :
    query (frame hq z i) a ≠ query (frame hq z j) b := by
  intro eq
  obtain ⟨r,hr⟩ := query_rotate eq
  cases j using Fin.cases with
  | zero => simp at lt
  | succ j =>
    exact good (.inr (.inl ⟨i,j,r,lt,by simpa [frame] using hr⟩))

/-- The source words at times 0 to m−1 supply the queries.
The m words in the record supply their answers. -/
private def addr (hq : 1024 ≤ q) (z : Trace q m) (k : Fin m × Fin 5) : Word q :=
  query (frame hq z k.1.castSucc) k.2

private theorem addr_inj (hq : 1024 ≤ q) {z : Trace q m} (good : ¬ Bad hq z) :
    Function.Injective (addr hq z) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  change query (frame hq z i.castSucc) a = query (frame hq z j.castSucc) b at eq
  have h : i = j := by
    apply Fin.ext
    by_cases lt : i.val < j.val
    · exact False.elim (no_repeat hq good (i := i.castSucc) (j := j.castSucc) lt eq)
    by_cases gt : j.val < i.val
    · exact False.elim (no_repeat hq good (i := j.castSucc) (j := i.castSucc) gt eq.symm)
    omega
  subst j
  rcases query_self eq with rfl|⟨c,hc⟩
  · rfl
  · exact False.elim (no_constant hq good _ c hc)

/-- A word lists the entries in the order used by VN. -/
private def tableOf (v : Word q → Fin q) : Table q q :=
  fun a b c d e => v fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | _ => e

private theorem tableOf_read (v : Word q → Fin q) (x : Word q) :
    read (tableOf v) x = v x := by
  unfold read tableOf
  apply congrArg v
  funext i
  have h : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases h i with rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem realizes (hq : 1024 ≤ q) {z : Trace q m} {f : Table q q}
    (h : ∀ k : Fin m × Fin 5, read f (addr hq z k) = z k.1 k.2) :
    record hq m f = z := by
  have same (n : Nat) (hn : n ≤ m) : traj hq f n = frame hq z ⟨n,by omega⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [traj_succ, ih (by omega)]
      let j : Fin m := ⟨n,hn⟩
      change step f (frame hq z j.castSucc) = frame hq z j.succ
      simp only [frame, Fin.cases_succ]
      exact funext (fun i => h (j,i))
  funext j
  change traj hq f (j.val+1) = z j
  exact (same _ j.isLt).trans (show frame hq z j.succ = z j by simp [frame])

private theorem chooseFill {X Y A B : Type} (u : A → X) (v : B → X)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (compl : ∀ x, (¬∃ i, u i = x) ↔ ∃ j, v j = x)
    (val : A → Y) (rest : B → Y) :
    ∃ g : X → Y, (∀ i, g (u i) = val i) ∧ (∀ j, g (v j) = rest j) := by
  classical
  let g := fun x => if h : ∃ i, u i = x then val (Classical.choose h)
    else rest (Classical.choose ((compl x).mp h))
  refine ⟨g, fun i => ?_, fun j => ?_⟩
  · have h : ∃ k, u k = u i := ⟨i,rfl⟩
    rw [show g (u i) = val (Classical.choose h) by simp only [g,dite_eq_left h]]
    exact congrArg val (hu (Classical.choose_spec h))
  · have h := (compl (v j)).mpr ⟨j,rfl⟩
    simp only [g,dite_eq_right h]
    exact congrArg rest (hv (Classical.choose_spec ((compl _).mp h)))

theorem extensions (hq : 1024 ≤ q) (z : Trace q m) (good : ¬ Bad hq z) :
    ∃ f : (Fin (q^5 - 5*m) → Fin q) → Table q q,
      Function.Injective f ∧ ∀ x, record hq m (f x) = z := by
  have used := indexOf (full_prod (a := Coded.fin m) (b := Coded.fin 5)
    (fun _ => rfl) (fun _ => rfl)) (addr_inj hq good)
  have free := used.complement _ (words_full q)
  change Index _ ((words q).m - m*5) at free
  rw [words_size,Nat.mul_comm m 5] at free
  obtain ⟨v,hv,ev⟩ := free
  let fill := chooseFill _ v (addr_inj hq good) hv ev (fun k => z k.1 k.2)
  let g := fun x => Classical.choose (fill x)
  refine ⟨fun x => tableOf (g x), ?_, fun x => realizes hq fun k => ?_⟩
  · intro x y eq
    funext j
    have e := congrArg (fun f => read f (v j)) eq
    simp only [tableOf_read] at e
    exact ((Classical.choose_spec (fill x)).2 j).symm.trans
      (e.trans ((Classical.choose_spec (fill y)).2 j))
  · rw [tableOf_read]
    exact (Classical.choose_spec (fill x)).1 k

theorem exceptional {n : Nat} (hq : 1024 ≤ q) (hm : 5*m ≤ q^5)
    (few : AtMost (fun z : Trace q m => Bad hq z) n) :
    AtMost (fun f => Bad hq (record hq m f)) (n * q^(q^5-5*m)) := by
  let e := (Coded.fin q).vector (q^5-5*m)
  have size : (tables q q).m = ((words q).vector m).m * e.m := by
    rw [tables_size,traces_size,show e.m = q^(q^5-5*m) from Coded.vector_size _ _,
      ← Nat.pow_add, Nat.add_sub_of_le hm]
  have ext := transfer (tables_full q q) (full_vector (words_full q) m)
    (show BlockLower.Full e from full_vector (a := Coded.fin q) (fun _ => rfl) _)
    size (record hq m) (extensions hq) few
  rwa [show e.m = q^(q^5-5*m) from Coded.vector_size _ _] at ext

end CA.Typical
