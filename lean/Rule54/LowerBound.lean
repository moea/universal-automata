import CatalogueSize
import CookTransfer
import QueueTransfer
import TheoremA

/-! Combine the three families. Theorem D supplies CircuitFamily with
the extra delay inequality from its parameter table. -/
namespace CA.Weak
open Detector CA.Strip54

def extra := Periodic.cert.map Prod.fst ++ Window.cert.map Prod.fst ++ Pairs.cert.map Prod.fst

theorem extra_rules (n : Nat) (hn : n ∈ extra) : Universal (Rule.ofNat n) := by
  simp only [extra,List.mem_append,List.mem_map] at hn
  rcases hn with (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩
  · exact columns a ha
  · exact windows a ha
  · exact pairs a ha

def CircuitFamily : Prop :=
  ∀ n ∈ rulesD, ∃ W H G d s p v, d < G ∧ RunsRule110With (Rule.ofNat n) W H G d s p v

private theorem families : Pairs.allRules = (rulesA ++ rulesD) ++ extra := by
  simp only [Pairs.allRules,Window.allRules,Periodic.allRules,previous,extra,List.append_assoc]

theorem listed (towers : CircuitFamily) (cook : Cook) (n : Nat) (hn : n ∈ Pairs.allRules) :
    Universal (Rule.ofNat n) := by
  rw [families,List.mem_append,List.mem_append] at hn
  rcases hn with (h|h)|h
  · exact intrinsic54 (theorem_A n h).1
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
    (withExchanges Pairs.allRules).length = 322 ∧ (withExchanges Pairs.allRules).Nodup ∧
    (∀ n ∈ withExchanges Pairs.allRules, n < 4096) ∧
    extra.length = 129 ∧ (extra.map representative).Nodup ∧
    (withExchanges extra).length = 252 ∧ (withExchanges extra).Nodup ∧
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

private theorem from_list {xs : List Nat} {k m : Nat}
    (len : xs.length = k) (distinct : (xs.map representative).Nodup)
    (size : (withExchanges xs).length = m) (unique : (withExchanges xs).Nodup)
    (range : ∀ n ∈ withExchanges xs, n < 4096)
    (sub : ∀ n ∈ xs, n ∈ Pairs.allRules)
    (proved : ∀ n ∈ xs, Universal (Rule.ofNat n)) : Bound xs k m :=
  ⟨catalogue_size.1,len,distinct,fun n hn =>
    representative_mem (range n (List.mem_append.mpr (.inl hn))),size,unique,
    fun n hn => ⟨range n hn,include_exchanges xs sub proved n hn⟩⟩

/-- The direct Rule 54 codes of Theorem F. -/
theorem rule54_bound : Bound extra 129 252 := by
  obtain ⟨_,_,_,a,b,c,d,e⟩ := counts
  exact from_list a b c d e (fun _ h => by rw [families]; exact List.mem_append.mpr (.inr h)) extra_rules

/-- The intrinsic rules and the direct Rule 54 codes, before exchange. -/
def unconditional := rulesA ++ extra

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem unconditional_counts :
    unconditional.length = 139 ∧ (unconditional.map representative).Nodup ∧
    (withExchanges unconditional).length = 272 ∧ (withExchanges unconditional).Nodup ∧
    (∀ n ∈ withExchanges unconditional, n < 4096) := by decide +kernel

/-- Apply the fixed grid of Theorem E to both A and F. -/
theorem unconditional_bound : Bound unconditional 139 272 := by
  obtain ⟨a,b,c,d,e⟩ := unconditional_counts
  apply from_list a b c d e
  · intro n hn
    rw [families,List.mem_append,List.mem_append]
    exact (List.mem_append.mp hn).imp Or.inl id
  · intro n hn
    rcases List.mem_append.mp hn with h | h
    · exact intrinsic54 (theorem_A n h).1
    · exact extra_rules n h

theorem combine (towers : CircuitFamily) (cook : Cook) : Bound Pairs.allRules 164 322 := by
  obtain ⟨a,b⟩ := Pairs.total
  obtain ⟨c,d,e,_⟩ := counts
  exact from_list a b c d e (fun _ h => h) (listed towers cook)

end CA.Weak
