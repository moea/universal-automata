import CatalogueSize
import CookTransfer
import QueueTransfer
import TheoremA

/-! Combine the three families. Theorem D supplies CircuitFamily with
the extra delay inequality from its parameter table. -/
namespace CA.Weak
open Detector CA.Strip54

def extra := rules ++ Periodic.cert.map Prod.fst ++ Pairs.cert.map Prod.fst

theorem extra_rules (n : Nat) (hn : n ∈ extra) : Universal (Rule.ofNat n) := by
  simp only [extra,List.mem_append,List.mem_map] at hn
  rcases hn with (h|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩
  · exact strip n h
  · exact columns a ha
  · exact pairs a ha

def CircuitFamily : Prop :=
  ∀ n ∈ rulesD, ∃ W H G d s p v, d < G ∧ RunsRule110With (Rule.ofNat n) W H G d s p v

theorem listed (towers : CircuitFamily) (cook : Cook) (n : Nat) (hn : n ∈ Pairs.allRules) :
    Universal (Rule.ofNat n) := by
  have e : Pairs.allRules = (rulesA ++ rulesD) ++ extra := by
    simp only [Pairs.allRules,Periodic.allRules,previous,extra,List.append_assoc]
  rw [e,List.mem_append,List.mem_append] at hn
  rcases hn with (h|h)|h
  · exact intrinsic cook (theorem_A n h).1
  · obtain ⟨_,_,_,_,_,_,_,delay,sim⟩ := towers n h
    exact circuit cook delay sim
  · exact extra_rules n h

/-- Append only the exchanges different from the supplied representatives. -/
def withExchanges (xs : List Nat) : List Nat :=
  xs ++ (xs.filter fun n => Pairs.exchangeNumber n != n).map Pairs.exchangeNumber

private def roundTrip (n : Nat) : Prop :=
  let r := (Rule.ofNat n).exch
  let s := Rule.ofNat (Pairs.exchangeNumber n)
  ∀ i : Fin 6, s.born i = r.born i ∧ s.surv i = r.surv i

private instance (n : Nat) : Decidable (roundTrip n) := by unfold roundTrip; infer_instance

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem numbers : ∀ n ∈ Pairs.allRules, roundTrip n := by decide +kernel

private theorem counts :
    (withExchanges Pairs.allRules).length = 256 ∧ (withExchanges Pairs.allRules).Nodup ∧
    (∀ n ∈ withExchanges Pairs.allRules, n < 4096) ∧
    extra.length = 94 ∧ (extra.map representative).Nodup ∧
    (withExchanges extra).length = 186 ∧ (withExchanges extra).Nodup ∧
    (∀ n ∈ withExchanges extra, n < 4096) := by decide +kernel
end

theorem include_exchanges (xs : List Nat) (sub : ∀ n ∈ xs, n ∈ Pairs.allRules)
    (h : ∀ n ∈ xs, Universal (Rule.ofNat n)) :
    ∀ n ∈ withExchanges xs, Universal (Rule.ofNat n) := by
  intro n hn
  rw [withExchanges,List.mem_append,List.mem_map] at hn
  rcases hn with hn|⟨m,hm,rfl⟩
  · exact h _ hn
  have mem := (List.mem_filter.mp hm).1
  have e := numbers m (sub m mem)
  have eq : Rule.ofNat (Pairs.exchangeNumber m) = (Rule.ofNat m).exch := by
    have b := funext fun i => (e i).1
    have s := funext fun i => (e i).2
    exact (congrArg (fun f => Rule.mk f (Rule.ofNat (Pairs.exchangeNumber m)).surv) b).trans
      (congrArg (Rule.mk (Rule.ofNat m).exch.born) s)
  rw [eq]
  exact (h m mem).exchange

/-- Both counts are accompanied by proofs of membership in the rule space,
distinctness and a halting reduction for every listed rule number. -/
def Bound (xs : List Nat) (count numbered : Nat) : Prop :=
  classes.length = 2080 ∧ xs.length = count ∧ (xs.map representative).Nodup ∧
  (∀ n ∈ xs, representative n ∈ classes) ∧
  (withExchanges xs).length = numbered ∧ (withExchanges xs).Nodup ∧
  ∀ n ∈ withExchanges xs, n < 4096 ∧ Universal (Rule.ofNat n)

theorem rule54_bound : Bound extra 94 186 := by
  obtain ⟨_,_,_,a,b,c,d,e⟩ := counts
  have sub : ∀ n ∈ extra, n ∈ Pairs.allRules := by
    intro n hn
    simp only [extra,List.mem_append] at hn
    simp only [Pairs.allRules,Periodic.allRules,List.mem_append]
    rcases hn with (h|h)|h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  exact ⟨catalogue_size.1,a,b,fun n hn =>
    representative_mem (e n (List.mem_append.mpr (.inl hn))),c,d,
    fun n hn => ⟨e n hn,include_exchanges extra sub extra_rules n hn⟩⟩

theorem combine (towers : CircuitFamily) (cook : Cook) : Bound Pairs.allRules 129 256 := by
  obtain ⟨a,b⟩ := Pairs.total
  obtain ⟨c,d,e,_⟩ := counts
  exact ⟨catalogue_size.1,a,b,fun n hn =>
    representative_mem (e n (List.mem_append.mpr (.inl hn))),c,d,fun n hn =>
    ⟨e n hn, include_exchanges _ (fun _ h => h) (listed towers cook) n hn⟩⟩

end CA.Weak
