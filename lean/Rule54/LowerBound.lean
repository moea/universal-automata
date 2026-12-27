import CatalogueSize
import CookTransfer
import StaggeredCodes
import StaggeredPairs
import Theorem461

/-! The direct Rule 54 encodings and the intrinsic rules give the
unconditional bound. Only the Rule 110 circuits require Cook. -/
namespace CA.Weak
open Detector CA.Strip54

/-- The five direct families of Theorem F, in the order of their certificates. -/
def extra : List Nat :=
  Periodic.cert.map Prod.fst ++ Window.cert.map Prod.fst ++ Pairs.cert.map Prod.fst ++
    Staggered.cert.map Prod.fst ++ (Staggered.Double.cert.map Prod.fst)

def unconditional := allIntrinsic ++ extra
def allRules := unconditional ++ rulesD

theorem extra_rules (n : Nat) (hn : n ∈ extra) : Universal (Rule.ofNat n) := by
  simp only [extra,List.mem_append,List.mem_map] at hn
  rcases hn with (((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩
  · exact columns a ha
  · exact windows a ha
  · exact pairs a ha
  · exact Staggered.universal (Staggered.valid a ha)
  · exact Staggered.Double.universal (Staggered.Double.valid a ha)

theorem unconditional_rules (n : Nat) (hn : n ∈ unconditional) : Universal (Rule.ofNat n) := by
  rcases List.mem_append.mp hn with ha|hf
  · exact intrinsic54 (theorem_A_all n ha).1
  · exact extra_rules n hf

def CircuitFamily : Prop :=
  ∀ n ∈ rulesD, ∃ W H G d s p v, d < G ∧ RunsRule110With (Rule.ofNat n) W H G d s p v

theorem listed (towers : CircuitFamily) (cook : Cook) (n : Nat) (hn : n ∈ allRules) :
    Universal (Rule.ofNat n) := by
  rcases List.mem_append.mp hn with h|h
  · exact unconditional_rules n h
  · obtain ⟨_,_,_,_,_,_,_,delay,sim⟩ := towers n h
    exact circuit cook delay sim

/-- Append only the exchanges different from the supplied representatives. -/
def withExchanges (xs : List Nat) : List Nat :=
  xs ++ (xs.filter fun n => Pairs.exchangeNumber n != n).map Pairs.exchangeNumber

private def roundTrip (n : Nat) : Prop :=
  let r := (Rule.ofNat n).exch
  let s := Rule.ofNat (Pairs.exchangeNumber n)
  ∀ i : Fin 6, s.born i = r.born i ∧ s.surv i = r.surv i

private instance (n : Nat) : Decidable (roundTrip n) := by unfold roundTrip; infer_instance

/-- Finite part of the counting argument, shared by the three bounds. -/
private def counts (xs : List Nat) (k m : Nat) : Prop :=
  xs.length = k ∧ (xs.map representative).Nodup ∧
    (withExchanges xs).length = m ∧ (withExchanges xs).Nodup ∧
    ∀ n ∈ withExchanges xs, n < 4096

private instance (xs : List Nat) (k m : Nat) : Decidable (counts xs k m) := by
  unfold counts
  infer_instance

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem numbers : ∀ n ∈ allRules, roundTrip n := by decide +kernel

theorem staggered_counts :
    Staggered.cert.length = 146 ∧ Staggered.Double.cert.length = 21 ∧
    (withExchanges (Staggered.cert.map Prod.fst ++ (Staggered.Double.cert.map Prod.fst))).length = 320 :=
  by decide +kernel

private theorem direct_counts : counts extra 296 572 := by decide +kernel
private theorem unconditional_counts : counts unconditional 307 594 := by decide +kernel
private theorem combined_counts : counts allRules 332 644 := by decide +kernel
end

theorem include_exchanges (xs : List Nat) (sub : ∀ n ∈ xs, n ∈ allRules)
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

private theorem from_list {xs : List Nat} {k m : Nat} (hc : counts xs k m)
    (sub : ∀ n ∈ xs, n ∈ allRules)
    (proved : ∀ n ∈ xs, Universal (Rule.ofNat n)) : Bound xs k m := by
  obtain ⟨len,distinct,size,unique,range⟩ := hc
  exact ⟨catalogue_size.1,len,distinct,fun n hn =>
    representative_mem (range n (List.mem_append.mpr (.inl hn))),size,unique,
    fun n hn => ⟨range n hn,include_exchanges xs sub proved n hn⟩⟩

private theorem sub_unconditional : ∀ n ∈ unconditional, n ∈ allRules :=
  fun _ h => List.mem_append.mpr (.inl h)

/-- All direct Rule 54 codes, with their exchanges. -/
theorem rule54_bound : Bound extra 296 572 :=
  from_list direct_counts
    (fun n h => sub_unconditional n (List.mem_append.mpr (.inr h))) extra_rules

/-- Apply the fixed grid of Theorem E to both A and F. -/
theorem unconditional_bound : Bound unconditional 307 594 :=
  from_list unconditional_counts sub_unconditional unconditional_rules

theorem combine (towers : CircuitFamily) (cook : Cook) : Bound allRules 332 644 :=
  from_list combined_counts (fun _ h => h) (listed towers cook)

end CA.Weak
