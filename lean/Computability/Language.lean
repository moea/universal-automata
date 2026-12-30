import Computability.Raw
import Computability.Occurrence

/-! # Semidecision for the full binary halting language

Search for a raw input and a finite computation. Serialization and a
bounded run are primitive recursive in all the data, including the
variable machine. Equality with the given word enforces the canonical
binary format. -/

namespace CA.Effective
open Rule54Lean SourceMachine Weak.InstanceBinary Primrec

namespace Raw

private def entryBits (p : Table) (a : Entry) : Bits :=
  Option.casesOn a [false] fun u =>
    true :: u.1 :: u.2.1 :: gamma (u.2.2 % count p + 1)

private def rowBits (p : Table) (r : Row) : Bits := entryBits p r.1 ++ entryBits p r.2

private theorem entry_bits (p : Table) (a : Entry) :
    entryBits p a = Weak.InstanceBinary.entry (entry p a) := by
  rcases a with _ | ⟨b,d,j⟩
  · rfl
  cases d <;> rfl

private theorem enumerate_rows (p : Table) {k : ℕ} (f : Fin k → Row) :
    (List.ofFn f).flatMap (rowBits p) =
      rows (fun i b => entry p (bif b then (f i).2 else (f i).1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ,List.flatMap_cons,ih,rows]
    simp only [rowBits,entry_bits]
    rfl

private theorem table_bits (p : Table) :
    (table p).flatMap (rowBits p) = rows (machine p) := by
  let f := fun i : Fin (count p) => (table p).getD i.val (none,none)
  have eq : List.ofFn f = table p := by
    apply List.ext_getElem
    · rw [List.length_ofFn]; rfl
    · intro i _ hi
      simp only [List.getElem_ofFn,f,List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
  rw [←eq,enumerate_rows]
  rfl

private theorem entryBits_prim : Primrec₂ entryBits := by
  let f := fun (z : Table × Entry) (u : Bool × Bool × ℕ) =>
    true :: u.1 :: u.2.1 :: gamma (u.2.2 % count z.1 + 1)
  have h : Primrec₂ f :=
    list_cons.comp (const true) <| list_cons.comp (fst.comp snd) <|
      list_cons.comp (fst.comp (snd.comp snd)) <| gamma_prim.comp <| succ.comp <|
        nat_mod.comp (snd.comp (snd.comp snd)) (count_prim.comp (fst.comp fst))
  exact option_casesOn snd (const [false]) h

private theorem tableBits_prim : Primrec fun p => rows (machine p) := by
  have hr : Primrec₂ rowBits :=
    list_append.comp (entryBits_prim.comp fst (fst.comp snd))
      (entryBits_prim.comp fst (snd.comp snd))
  exact (list_flatMap table_prim hr).of_eq table_bits

/-- Exact Appendix D serialization with a variable table and arbitrary tape. -/
theorem serialize_prim : Primrec serialize := by
  have head : Primrec fun v : Input => header (machine v.1) (state v.1 v.2.1) :=
    list_append.comp
      (list_append.comp (gamma_prim.comp (count_prim.comp fst)) (tableBits_prim.comp fst))
      (gamma_prim.comp (succ.comp (nat_mod.comp (fst.comp snd) (count_prim.comp fst))))
  exact list_append.comp (list_append.comp
    (list_concat.comp head (fst.comp (snd.comp (snd.comp snd))))
    (listed_prim.comp (fst.comp (snd.comp snd))))
    (listed_prim.comp (snd.comp (snd.comp (snd.comp snd))))



private def act (x : Config) (u : Bool × Bool × ℕ) : Config :=
  let l := x.2.1
  let r := x.2.2.2
  bif u.2.1 then (u.2.2,u.1 :: l,r.headD false,r.tail)
  else (u.2.2,l.tail,l.headD false,u.1 :: r)

private def step (p : Table) (x : Config) : Option Config :=
  (select p (x.1 % count p) x.2.2.1).map (act x)

private theorem act_prim : Primrec₂ act := by
  let L := Config × Bool × Bool × ℕ
  have hd : Primrec (fun a : Bits => a.headD false) := by
    simp only [List.headD_eq_head?_getD]
    exact option_getD.comp list_head? (const false)
  have l : Primrec (fun z : L => z.1.2.1) := fst.comp (snd.comp fst)
  have r : Primrec (fun z : L => z.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have q : Primrec (fun z : L => z.2.2.2) := snd.comp (snd.comp snd)
  have b : Primrec (fun z : L => z.2.1) := fst.comp snd
  exact Primrec.cond (fst.comp (snd.comp snd))
    (q.pair ((list_cons.comp b l).pair ((hd.comp r).pair (list_tail.comp r))))
    (q.pair ((list_tail.comp l).pair ((hd.comp l).pair (list_cons.comp b r))))

private theorem step_prim : Primrec₂ step := by
  have get : Primrec fun z : Table × Config =>
      select z.1 (z.2.1 % count z.1) z.2.2.2.1 :=
    select_prim.comp (fst.pair ((nat_mod.comp (fst.comp snd) (count_prim.comp fst)).pair
      (fst.comp (snd.comp (snd.comp snd)))))
  have h : Primrec₂ (fun z : Table × Config => act z.2) :=
    act_prim.comp (snd.comp fst) snd
  exact option_map get h

private theorem step_correct (p : Table) (x : Config) :
    U15Universal.sourceStep (machine p) (start p x) = (step p x).map (start p) := by
  rcases x with ⟨s,l,b,r⟩
  simp only [U15Universal.sourceStep,step,machine,start,state,entry]
  cases select p (s % count p) b with
  | none => rfl
  | some u =>
    obtain ⟨_,d,_⟩ := u
    cases d <;> rfl

/-- The total iteration stays on its first stopped configuration. -/
private def advance (p : Table) (x : Config) : Config := (step p x).getD x

private def accepts (v : Input) (k : ℕ) : Prop :=
  step v.1 ((advance v.1)^[k] v.2) = none

private theorem accepts_prim : PrimrecRel accepts := by
  have a : Primrec₂ advance := option_getD.comp (step_prim.comp fst snd) snd
  have b : Primrec₂ (fun z : Input × ℕ => advance z.1.1) :=
    a.comp (fst.comp (fst.comp fst)) snd
  have run : Primrec (fun z : Input × ℕ => (advance z.1.1)^[z.2] z.1.2) :=
    nat_iterate snd (snd.comp fst) b
  exact Primrec.eq.comp (step_prim.comp (fst.comp fst) run) (const none)

/-- Evaluation at some finite budget is equivalent to stopping. -/
private theorem halts (v : Input) : (toInstance v).halts ↔ ∃ t, accepts v t := by
  rcases v with ⟨p,x⟩
  change (∃ k, Tag.StopsIn (U15Universal.sourceStep (machine p)) k (start p x)) ↔
    ∃ t, step p ((advance p)^[t] x) = none
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    induction k generalizing x with
    | zero =>
      cases h with
      | stop h => simpa [step_correct] using h
    | succ k ih =>
      cases h with
      | more h u =>
        rw [step_correct] at h
        obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [Function.iterate_succ_apply,show advance p x = y by simp [advance,hy]]
        exact ih y u
  · rintro ⟨t,h⟩
    induction t generalizing x with
    | zero => exact ⟨0,.stop (by rw [step_correct]; exact congrArg (Option.map (start p)) h)⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply] at h
      cases e : step p x with
      | none => exact ⟨0,.stop (by rw [step_correct,e]; rfl)⟩
      | some y =>
        rw [show advance p x = y by simp [advance,e]] at h
        obtain ⟨k,hk⟩ := ih y h
        exact ⟨k+1,.more (by rw [step_correct,e]; rfl) hk⟩

/-- Use an ordinary Mathlib code only for the witness enumeration.
The actual input and its comparison use the paper's binary format. -/
private def witness (k : ℕ) : Input × ℕ := (Encodable.decode k).getD default

private theorem witness_prim : Primrec witness :=
  option_getD.comp Primrec.decode (const default)

private theorem checked : REPred (fun b : Bits => ∃ v, serialize v = b ∧ (toInstance v).halts) := by
  have check : PrimrecRel fun b k =>
      serialize (witness k).1 = b ∧ accepts (witness k).1 (witness k).2 :=
    (Primrec.eq.comp (serialize_prim.comp (fst.comp (witness_prim.comp snd))) fst).and
      (accepts_prim.comp (fst.comp (witness_prim.comp snd)) (snd.comp (witness_prim.comp snd)))
  refine (exists_re check).of_eq fun b => ?_
  constructor
  · rintro ⟨k,e,h⟩
    exact ⟨_,e,(halts _).mpr ⟨_,h⟩⟩
  · rintro ⟨v,e,h⟩
    obtain ⟨k,stop⟩ := (halts v).mp h
    exact ⟨Encodable.encode (v,k), by simpa [witness] using And.intro e stop⟩

end Raw

/-- The computably enumerable language of arbitrary encoded machines,
including every initial control and both finite tape lists. Strings
outside the syntax are excluded by equality with a valid encoding. -/
theorem haltingCode_re : REPred haltingCode := by
  refine Raw.checked.of_eq fun b => ?_
  constructor
  · rintro ⟨v,e,h⟩
    exact ⟨Raw.toInstance v,decode_iff.mpr e,h⟩
  · rintro ⟨z,d,h⟩
    refine ⟨Raw.represent z, ?_⟩
    rw [Raw.serialize,Raw.toInstance_represent]
    exact ⟨decode_iff.mp d,h⟩

end CA.Effective
