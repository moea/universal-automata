import Universal.BlockLower

/-! Counting finite predicates without requiring a decision procedure for
the existence of a simulation. All sizes are exact natural numbers. -/
namespace CA.Typical
open BlockLower

variable {X Y Z : Type} {p r : X → Prop} {n m : Nat}

/-- At most n objects satisfy p, witnessed by distinct names for them. -/
def AtMost (p : X → Prop) (n : Nat) : Prop :=
  ∃ name : {x // p x} → Fin n, Function.Injective name

theorem AtMost.mono (h : AtMost p n) (le : n ≤ m) : AtMost p m := by
  obtain ⟨name, hinj⟩ := h
  exact ⟨fun x => ⟨(name x).val, Nat.lt_of_lt_of_le (name x).isLt le⟩,
    fun _ _ e => hinj (Fin.ext (congrArg (@Fin.val m) e))⟩

theorem AtMost.sub (h : AtMost p n) (hr : ∀ x, r x → p x) : AtMost r n := by
  obtain ⟨name, hinj⟩ := h
  exact ⟨fun x => name ⟨x.val, hr x.val x.property⟩,
    fun _ _ e => Subtype.ext (congrArg (@Subtype.val _ p) (hinj e))⟩

theorem AtMost.union (h : AtMost p n) (g : AtMost r m) :
    AtMost (fun x => p x ∨ r x) (n+m) := by
  classical
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  let k : {x // p x ∨ r x} → Fin n ⊕ Fin m :=
    fun x => if e : p x.val then .inl (a ⟨x.val,e⟩) else .inr (b ⟨x.val,x.property.resolve_left e⟩)
  let c := (Coded.fin n).sum (Coded.fin m)
  refine ⟨fun x => c.enc (k x), ?_⟩
  intro x y e
  have eq : k x = k y := by simpa only [c.dec_enc] using congrArg c.dec e
  unfold k at eq
  split at eq <;> split at eq
  · exact Subtype.ext (congrArg (@Subtype.val _ p) (ha (Sum.inl.inj eq)))
  · contradiction
  · contradiction
  · exact Subtype.ext (congrArg (@Subtype.val _ r) (hb (Sum.inr.inj eq)))

theorem byCode (c : Coded Y) (f : {x // p x} → Y) (h : Function.Injective f) :
    AtMost p c.m := by
  refine ⟨fun x => c.enc (f x), ?_⟩
  intro i j e
  exact h (by simpa only [c.dec_enc] using congrArg c.dec e)

/-- Count a union parametrized by a finite code. -/
theorem byCases (c : Coded Y) (r : Y → X → Prop)
    (h : ∀ i, AtMost (r i) n) : AtMost (fun x => ∃ i, r i x) (c.m * n) := by
  let a := fun i => Classical.choose (h i)
  let k := fun x : {x // ∃ i, r i x} => Classical.choose x.property
  let z := fun x : {x // ∃ i, r i x} => (⟨x.val, Classical.choose_spec x.property⟩ : {y // r (k x) y})
  refine byCode (c.prod (Coded.fin n)) (fun x => (k x, a (k x) (z x))) ?_
  have aux {i j : Y} (u : {x // r i x}) (v : {x // r j x})
      (eq : (i,a i u) = (j,a j v)) : u.val = v.val := by
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    exact congrArg Subtype.val (Classical.choose_spec (h i) e)
  exact fun x y eq => Subtype.ext (aux (z x) (z y) eq)

/-- A list without repetitions covering exactly the members of p. -/
def Index (p : X → Prop) (n : Nat) :=
  ∃ u : Fin n → X, Function.Injective u ∧ ∀ x, p x ↔ ∃ i, u i = x

theorem Index.bound (h : Index p n) : AtMost p n := by
  obtain ⟨u,_,hu⟩ := h
  let h' := fun x : {x // p x} => (hu x.val).mp x.property
  refine ⟨fun x => Classical.choose (h' x), ?_⟩
  intro x y e
  exact Subtype.ext ((Classical.choose_spec (h' x)).symm.trans
    ((congrArg u e).trans (Classical.choose_spec (h' y))))

theorem Index.le (h : Index p n) (b : AtMost p m) : n ≤ m := by
  obtain ⟨u,hu,mem⟩ := h
  obtain ⟨v,hv⟩ := b
  exact count (a := Coded.fin n) (fun _ => rfl) (Coded.fin m)
    (fun i => v ⟨u i, (mem _).mpr ⟨i,rfl⟩⟩)
    (fun _ _ e => hu (congrArg Subtype.val (hv e)))

private theorem partitionAux (l : List X) (nd : l.Nodup) (p : X → Prop) :
    ∃ n m, n + m = l.length ∧ Index (fun x => x ∈ l ∧ p x) n ∧
      Index (fun x => x ∈ l ∧ ¬ p x) m := by
  induction l with
  | nil =>
    have empty : Index (fun _ : X => False) 0 :=
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => ⟨False.elim,fun ⟨i,_⟩ => Fin.elim0 i⟩⟩
    exact ⟨0,0,rfl,by simpa using empty,by simpa using empty⟩
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨n,m,len,h,g⟩ := ih nd
    have add {r : X → Prop} {k} (u : Index (fun x => x ∈ l ∧ r x) k) (yes : r a) :
        Index (fun x => x ∈ a::l ∧ r x) (k+1) := by
      obtain ⟨v,hv,ev⟩ := u
      have ne (i) : v i ≠ a := fun eq => fresh ((ev a).mpr ⟨i,eq⟩).1
      let w := fun i : Fin (k+1) => (Fin.cases a v i : X)
      refine ⟨w,?_,?_⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [w,ne,Ne.symm (ne _),hv.eq_iff]
      · intro x
        constructor
        · rintro ⟨hmem,hx⟩
          rcases List.mem_cons.mp hmem with rfl|mem
          · exact ⟨0,rfl⟩
          · obtain ⟨i,hi⟩ := (ev x).mp ⟨mem,hx⟩
            exact ⟨i.succ, by simpa [w] using hi⟩
        · rintro ⟨i,rfl⟩
          cases i using Fin.cases with
          | zero => exact ⟨List.mem_cons_self,yes⟩
          | succ j =>
            have hj := (ev _).mpr ⟨j,rfl⟩
            simpa [w] using And.intro (List.mem_cons_of_mem a hj.1) hj.2
    have skip {r : X → Prop} {k} (u : Index (fun x => x ∈ l ∧ r x) k) (no : ¬ r a) :
        Index (fun x => x ∈ a::l ∧ r x) k := by
      have eq : (fun x => x ∈ a::l ∧ r x) = (fun x => x ∈ l ∧ r x) := by
        funext x; simp only [List.mem_cons]; grind
      exact eq.symm ▸ u
    by_cases hp : p a
    · exact ⟨n+1,m,by simp; omega,add h hp,skip g (by simp [hp])⟩
    · exact ⟨n,m+1,by simp; omega,skip h hp,add g hp⟩

theorem splitIndex (c : Coded X) (full : BlockLower.Full c) (p : X → Prop) :
    ∃ n m, n + m = c.m ∧ Index p n ∧ Index (fun x => ¬p x) m := by
  let l := (List.finRange c.m).map c.dec
  have nd : l.Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne eq => ne (by simpa only [full _] using congrArg c.enc eq))
      (List.nodup_finRange _))
  have all (x : X) : x ∈ l := List.mem_map.mpr ⟨c.enc x,List.mem_finRange _,c.dec_enc _⟩
  simpa only [all,true_and,show l.length = c.m by simp [l]] using partitionAux l nd p

theorem Index.complement (c : Coded X) (full : BlockLower.Full c) (h : Index p n) :
    Index (fun x => ¬ p x) (c.m-n) := by
  obtain ⟨k,m,eq,hk,hm⟩ := splitIndex c full p
  have := h.le hk.bound
  have := hk.le h.bound
  rw [show c.m-n = m by omega]
  exact hm

theorem indexOf {c : Coded X} (h : BlockLower.Full c) {u : X → Y}
    (inj : Function.Injective u) : Index (fun y => ∃ x, u x = y) c.m := by
  refine ⟨fun i => u (c.dec i),fun i j e => ?_,fun y => ?_⟩
  · simpa only [h _] using congrArg c.enc (inj e)
  · exact ⟨fun ⟨x,ex⟩ => ⟨c.enc x,by simpa only [c.dec_enc] using ex⟩,
      fun ⟨i,ei⟩ => ⟨c.dec i,ei⟩⟩

theorem exceptOne (i : Fin n) : Index (fun j => j ≠ i) (n-1) := by
  have h : Index (fun j => j = i) 1 := ⟨fun _ => i,
    fun _ _ _ => Fin.ext (by omega), fun _ => ⟨fun e => ⟨0,e.symm⟩,fun ⟨_,e⟩ => e.symm⟩⟩
  exact h.complement (Coded.fin n) (fun _ => rfl)

/-- Every good record has at least the average number of realisations.
Hence the fraction of bad objects is at most the fraction of bad records. -/
theorem transfer {c : Coded X} {d : Coded Y} {e : Coded Z}
    (hc : BlockLower.Full c) (hd : BlockLower.Full d) (he : BlockLower.Full e)
    (size : c.m = d.m * e.m) (r : X → Y) {bad : Y → Prop}
    (lift : ∀ y, ¬bad y → ∃ f : Z → X, Function.Injective f ∧ ∀ z, r (f z) = y)
    (bound : AtMost bad n) : AtMost (fun x => bad (r x)) (n * e.m) := by
  obtain ⟨b,g,total,bx,gx⟩ := splitIndex c hc fun x => bad (r x)
  obtain ⟨a,k,sy,by',gy⟩ := splitIndex d hd bad
  have small := by'.le bound
  obtain ⟨u,inj,hu⟩ := gy
  let l := fun i => lift (u i) ((hu _).mpr ⟨i,rfl⟩)
  let f := fun t : Fin k × Z => Classical.choose (l t.1) t.2
  have rf (t : Fin k × Z) : r (f t) = u t.1 := (Classical.choose_spec (l t.1)).2 _
  have fi : Function.Injective f := by
    rintro ⟨i,z⟩ ⟨j,z'⟩ eq
    have same : i = j := inj ((rf _).symm.trans ((congrArg r eq).trans (rf _)))
    subst j
    exact congrArg (Prod.mk i) ((Classical.choose_spec (l i)).1 eq)
  have gt : k * e.m ≤ g := by
    apply (indexOf (full_prod (a := Coded.fin k) (fun _ => rfl) he) fi).le
    exact gx.bound.sub (fun x ⟨t,ht⟩ => by rw [← ht,rf]; exact (hu _).mpr ⟨t.1,rfl⟩)
  rw [size,←sy,Nat.add_mul] at total
  exact bx.bound.mono (Nat.le_trans (by omega : b ≤ a*e.m) (Nat.mul_le_mul_right _ small))

end CA.Typical
