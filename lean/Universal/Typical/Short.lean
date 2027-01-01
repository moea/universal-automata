import Universal.Typical.Trace
import Universal.Typical.Multi
import Universal.Typical.Budget

/-! Counting small simulations on orbits covering all symbols. First recover
the code from seven blocks and the recorded orbit. Then the two saved masks
distinguish the possible maps on the five-site quotient. -/
namespace CA.Typical
open BlockLower

variable {q b m : Nat} {F : Automaton Bool} {f f' : Table q q}

/-- Some exact simulation, with any delay and drift, meets the area cutoff. -/
def SmallArea (F : Automaton Bool) (f : Table q q) : Prop :=
  ∃ (w : Int) (g : Nat) (dx dy : Int), RunsDrift F.step (VN f).step w g dx dy ∧
    10*w.toNat^2 ≤ q^5*q.log2

private abbrev Summary (q b m : Nat) :=
  (Fin b × (Fin 7 → Fin b → Fin b → Bool)) ×
  (Trace q m × ((Word q → Bool) × (Word q → Bool)))

private def bit : Coded Bool := ⟨2, fun v => ⟨v.toNat, by cases v <;> decide⟩,
    fun i => i.val == 1, fun v => by cases v <;> rfl⟩

private def masks (q : Nat) : Coded (Word q → Bool) :=
  let bits := bit.vector (words q).m
  ⟨bits.m, fun f => bits.enc (fun i => f ((words q).dec i)),
   fun i z => bits.dec i ((words q).enc z), fun f => by
     funext z
     simp only [Coded.dec_enc]⟩

private def summaries (q b m : Nat) : Coded (Summary q b m) :=
  let picture := (Coded.fin b).prod (((bit.vector b).vector b).vector 7)
  picture.prod (((words q).vector m).prod ((masks q).prod (masks q)))

private theorem summaries_size (q b m : Nat) :
    (summaries q b m).m =
      b * 2^(7*b^2) * (q^(5*m) * (2^(q^5) * 2^(q^5))) := by
  simp only [summaries, Coded.prod, masks, Coded.vector_size, words_size,
    bit, Coded.fin, ← Nat.pow_mul, Nat.pow_two, Nat.mul_comm (b*b) 7]

private structure Witness (F : Automaton Bool) (f : Table q q) (b : Nat) where
  w : Int
  g : Nat
  dx : Int
  dy : Int
  φ : Fin q → Config Bool
  pos : 0 < w
  bound : w.toNat ≤ b
  inj : BlockInjective w φ
  reset : ∀ c i j, iter F.step g (enc w φ c) (i+dx) (j+dy) = enc w φ ((VN f).step c) i j

private def Witness.planes (a : Witness F f b) : Word q → Config Bool :=
  enc a.w a.φ ∘ plane

private theorem Witness.action (a : Witness F f b) : Realized F a.planes (step f) := by
  refine ⟨a.g, a.dx, a.dy, fun z i j => ?_⟩
  simp only [planes, Function.comp_apply, a.reset, plane_step]

/-- Index the side from zero and extend the seven blocks to the common bound b. -/
private noncomputable def summary (hq : 1024 ≤ q) (m : Nat) (a : Witness F f b) :
    Summary q b m :=
  ((⟨a.w.toNat-1, by have := a.pos; have := a.bound; omega⟩,
    fun s i j => if i.val < a.w ∧ j.val < a.w then
        a.φ (labels hq f s) i.val j.val else false),
   record hq m f, tag F a.planes (step f))

private theorem visits (hq : 1024 ≤ q) (good : ¬Bad hq (record hq m f)) (z : Fin q) :
    ∃ n, n ≤ m ∧ ∃ i, traj hq f n i = z := by
  apply Classical.byContradiction
  intro miss
  exact good (.inr (.inr ⟨z, fun j k e => miss ⟨j.val+1,j.isLt,k,e⟩⟩))

private theorem summary_inj (hq : 1024 ≤ q) (a : Witness F f b) (a' : Witness F f' b)
    (good : ¬Bad hq (record hq m f)) (eq : summary hq m a = summary hq m a') : f = f' := by
  obtain ⟨picture,data⟩ := Prod.mk.inj eq
  obtain ⟨side,pixels⟩ := Prod.mk.inj picture
  obtain ⟨tr,tags⟩ := Prod.mk.inj data
  have same : a.w = a'.w := by
    have hs : a.w.toNat-1 = a'.w.toNat-1 := congrArg Fin.val side
    have := a.pos
    have := a'.pos
    omega
  have orbit (n) (hn : n ≤ m) : traj hq f n = traj hq f' n := by
    cases n with
    | zero => rfl
    | succ k => exact congrFun tr ⟨k,hn⟩
  have restored : enc a.w a.φ = enc a'.w a'.φ := by
    have reset := a'.reset
    rw [← same] at reset ⊢
    apply recover hq a.pos a.reset reset orbit (visits hq good)
    intro s i j hi hi' hj hj'
    have := a.bound
    let u : Fin b := ⟨i.toNat, by omega⟩
    let v : Fin b := ⟨j.toNat, by omega⟩
    have e := congrFun (congrFun (congrFun pixels s) u) v
    simpa only [u,v,Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj,← same, hi',hj',
      and_self, ite_true] using e
  have planes_eq : a'.planes = a.planes := by unfold Witness.planes; rw [restored]
  have action := a'.action
  rw [planes_eq] at tags action
  exact step_inj (tag_inj (words q) ((decode a.pos a.inj).comp plane_inj) a.action action tags)

/-- Among the tables with a good trajectory, those admitting at least one
small simulation save a full base-q digit. -/
theorem short_count (F : Automaton Bool) {q : Nat} (hq : 1024 ≤ q) :
    AtMost (fun f => ¬ Bad hq (record hq (q^2/4) f) ∧ SmallArea F f) (q^(q^5-1)) := by
  obtain ⟨b, fit, bound⟩ := budget hq
  rw [← summaries_size] at bound
  let m := q^2/4
  let ok := fun f => ¬Bad hq (record hq m f) ∧ SmallArea F f
  have existsWitness (x : {f // ok f}) : Nonempty (Witness F x.val b) := by
    obtain ⟨w,g,dx,dy,⟨φ,hp,_,inj,reset⟩,ha⟩ := x.property.2
    exact ⟨⟨w,g,dx,dy,φ,hp,fit _ ha,inj,reset⟩⟩
  let choose := fun x => Classical.choice (existsWitness x)
  apply AtMost.mono _ bound
  refine byCode (summaries q b m) (fun x => summary hq m (choose x)) ?_
  intro x y eq
  exact Subtype.ext (summary_inj hq (choose x) (choose y) x.property.1 eq)

end CA.Typical
