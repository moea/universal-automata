import CatalogueSize
import Direct54
import TheoremA
import TowerTransfer
import Universal.Stripe81
import Circuits.R452
import Circuits.R1476
import Circuits.R1736
import Circuits.R1808
import Circuits.R1816
import Circuits.R1872
import Circuits.R1880
import Circuits.R1988
import Circuits.R3200
import Circuits.R3208
import Circuits.R3216
import Circuits.R3232
import Circuits.R3240
import Circuits.R3248
import Circuits.R3264
import Circuits.R3272
import Circuits.R3280
import Circuits.R3296
import Circuits.R3304
import Circuits.R3712
import Circuits.R3720
import Circuits.R3744
import Circuits.R3776
import Circuits.R3784
import Circuits.R3808

/-! All three families have a halting reduction via the Rule 54 detector.
The numerical checks below also cover the extension by 1121, whose
reduction via Rule 110 is supplied separately in UniversalCount. -/
namespace CA.Weak
open Detector CA.Strip54

/-- The intrinsic, direct and circuit families in certificate order. -/
def allRules := allIntrinsic ++ extra ++ rulesD

/-- One additional representative with a direct Rule 110 strip. -/
def augmented := 1121 :: allRules

theorem extra_rules (n : Nat) (hn : n ∈ extra) : Universal (Rule.ofNat n) :=
  (Staggered.direct hn).1

private def HasTower (n : Nat) : Prop :=
  ∃ W H G d s p v, d < G ∧ RunsRule54With (Rule.ofNat n) W H G d s p v

private def witness {n W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (h : RunsRule54With (Rule.ofNat n) W H G d s p v) (hd : d < G) :
    {n : Nat // HasTower n} :=
  ⟨n, W, H, G, d, s, p, v, hd, h⟩

/-- Each import supplies its own rule number, geometry and readout. -/
private def certified : List {n : Nat // HasTower n} := [
  witness Stripe.rule81_54 (by decide),
  witness Circuit452.runs (by decide),
  witness Circuit1476.runs (by decide),
  witness Circuit1736.runs (by decide),
  witness Circuit1808.runs (by decide),
  witness Circuit1816.runs (by decide),
  witness Circuit1872.runs (by decide),
  witness Circuit1880.runs (by decide),
  witness Circuit1988.runs (by decide),
  witness Circuit3200.runs (by decide),
  witness Circuit3208.runs (by decide),
  witness Circuit3216.runs (by decide),
  witness Circuit3232.runs (by decide),
  witness Circuit3240.runs (by decide),
  witness Circuit3248.runs (by decide),
  witness Circuit3264.runs (by decide),
  witness Circuit3272.runs (by decide),
  witness Circuit3280.runs (by decide),
  witness Circuit3296.runs (by decide),
  witness Circuit3304.runs (by decide),
  witness Circuit3712.runs (by decide),
  witness Circuit3720.runs (by decide),
  witness Circuit3744.runs (by decide),
  witness Circuit3776.runs (by decide),
  witness Circuit3784.runs (by decide),
  witness Circuit3808.runs (by decide)]

/-- Each class of Theorem D has a Rule 54 tower for every input and generation. -/
theorem circuits (n : Nat) (hn : n ∈ rulesD) :
    ∃ W H G d s p v, d < G ∧ RunsRule54With (Rule.ofNat n) W H G d s p v := by
  have index : certified.map Subtype.val = rulesD := rfl
  rw [← index, List.mem_map] at hn
  obtain ⟨w, _, rfl⟩ := hn
  exact w.property

/-- The same geometry works for the exchanged rule with the opposite readout. -/
theorem circuits_exchange (n : Nat) (hn : n ∈ rulesD) :
    ∃ W H G d s p v, d < G ∧ RunsRule54With (Rule.ofNat n) W H G d s p v ∧
      RunsRule54With (Rule.ofNat n).exch W H G d s p (!v) := by
  obtain ⟨W, H, G, d, s, p, v, delay, sim⟩ := circuits n hn
  exact ⟨W, H, G, d, s, p, v, delay, sim, sim.exch⟩

theorem all_towers54 (n : Nat) (hn : n ∈ rulesD) : Universal (Rule.ofNat n) := by
  obtain ⟨_, _, _, _, _, _, _, delay, sim⟩ := circuits n hn
  exact circuit54 (by omega) sim

/-- All three constructions keep the three distinct offsets after rescaling. -/
theorem three_grid_rules (n : Nat) (hn : n ∈ allRules) : ThreeGrid (Rule.ofNat n) := by
  simp only [allRules, List.mem_append] at hn
  rcases hn with (ha | hf) | hd
  · exact intrinsic54_three (thirteen_universal_classes n ha).1
  · obtain ⟨_,_,observes,_⟩ := (Staggered.certified hf).1
    exact observes.threeGrid
  · obtain ⟨_,_,_,_,_,_,_,delay,sim⟩ := circuits n hd
    exact circuit54_three (by omega) sim

theorem unconditional_rules (n : Nat) (hn : n ∈ allRules) : Universal (Rule.ofNat n) :=
  (three_grid_rules n hn).universal

/-- Append only the exchanges different from the supplied representatives. -/
def withExchanges (xs : List Nat) : List Nat :=
  xs ++ (xs.filter fun n => exchange n != n).map exchange

private def roundTrip (n : Nat) : Prop :=
  let r := (Rule.ofNat n).exch
  let s := Rule.ofNat (exchange n)
  ∀ i : Fin 6, s.born i = r.born i ∧ s.surv i = r.surv i

private instance (n : Nat) : Decidable (roundTrip n) := by unfold roundTrip; infer_instance

/-- Finite part of the counting argument, shared by the bounds below. -/
private structure Counts (xs : List Nat) (k m : Nat) : Prop where
  classCount : xs.length = k
  distinct : (xs.map representative).Nodup
  ruleCount : (withExchanges xs).length = m
  unique : (withExchanges xs).Nodup
  inRange : ∀ n ∈ withExchanges xs, n < 4096
  exchangeOK : ∀ n ∈ xs, roundTrip n

private instance (xs : List Nat) (k m : Nat) : Decidable (Counts xs k m) :=
  decidable_of_iff
    (xs.length = k ∧ (xs.map representative).Nodup ∧
      (withExchanges xs).length = m ∧ (withExchanges xs).Nodup ∧
      (∀ n ∈ withExchanges xs, n < 4096) ∧ (∀ n ∈ xs, roundTrip n))
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩, fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem staggered_counts :
    Staggered.cert.length = 146 ∧ Staggered.Double.cert.length = 21 ∧
    (withExchanges (Staggered.cert.map Prod.fst ++ (Staggered.Double.cert.map Prod.fst))).length = 320 :=
  by decide +kernel

private theorem direct_counts : Counts extra 296 572 := by decide +kernel
private theorem census_counts : Counts (extra ++ rulesD) 322 624 := by decide +kernel
private theorem combined_counts : Counts allRules 335 650 := by decide +kernel
private theorem augmented_counts : Counts augmented 336 652 := by decide +kernel
end

private theorem include_exchanges {P : Rule → Prop} (xs : List Nat) (numbers : ∀ n ∈ xs, roundTrip n)
    (h : ∀ n ∈ xs, P (Rule.ofNat n) ∧ P (Rule.ofNat n).exch) :
    ∀ n ∈ withExchanges xs, P (Rule.ofNat n) := by
  intro n hn
  rw [withExchanges,List.mem_append,List.mem_map] at hn
  rcases hn with hn|⟨m,hm,rfl⟩
  · exact (h _ hn).1
  have mem := (List.mem_filter.mp hm).1
  have e := numbers m mem
  have eq : Rule.ofNat (exchange m) = (Rule.ofNat m).exch := by
    have b := funext fun i => (e i).1
    have s := funext fun i => (e i).2
    exact (congrArg (fun f => Rule.mk f (Rule.ofNat (exchange m)).surv) b).trans
      (congrArg (Rule.mk (Rule.ofNat m).exch.born) s)
  rw [eq]
  exact (h m mem).2

/-- Reuse the checked decoding of exchanged numbers for other observers. -/
theorem census_numbers {P : Rule → Prop}
    (h : ∀ n ∈ extra ++ rulesD, P (Rule.ofNat n) ∧ P (Rule.ofNat n).exch) :
    ∀ n ∈ withExchanges (extra ++ rulesD), P (Rule.ofNat n) :=
  include_exchanges _ census_counts.exchangeOK h

/-- Both counts come with certificates of membership in the rule space,
distinctness and the specified property for every listed rule number. -/
def BoundFor (P : Rule → Prop) (xs : List Nat) (count numbered : Nat) : Prop :=
  classes.length = 2080 ∧ xs.length = count ∧ (xs.map representative).Nodup ∧
  (∀ n ∈ xs, representative n ∈ classes) ∧
  (withExchanges xs).length = numbered ∧ (withExchanges xs).Nodup ∧
  ∀ n ∈ withExchanges xs, n < 4096 ∧ P (Rule.ofNat n)

private theorem from_pairs {P : Rule → Prop} {xs : List Nat} {k m : Nat} (hc : Counts xs k m)
    (proved : ∀ n ∈ xs, P (Rule.ofNat n) ∧ P (Rule.ofNat n).exch) : BoundFor P xs k m := by
  obtain ⟨len,distinct,size,unique,range,numbers⟩ := hc
  exact ⟨catalogue_size.1,len,distinct,fun n hn =>
    representative_mem (range n (List.mem_append.mpr (.inl hn))),size,unique,
    fun n hn => ⟨range n hn,include_exchanges xs numbers proved n hn⟩⟩

theorem BoundFor.all {P : Rule → Prop}
    (h : ∀ n ∈ allRules, P (Rule.ofNat n) ∧ P (Rule.ofNat n).exch) :
    BoundFor P allRules 335 650 := from_pairs combined_counts h

/-- Subcatalogues inherit the exchange check and the range of each
representative. The caller checks the two sizes and distinctness. -/
theorem BoundFor.sublist {P : Rule → Prop} {xs : List Nat} {k m : Nat}
    (subset : ∀ n ∈ xs, n ∈ allRules)
    (sizes : xs.length = k ∧ (xs.map representative).Nodup ∧
      (withExchanges xs).length = m ∧ (withExchanges xs).Nodup)
    (h : ∀ n ∈ xs, P (Rule.ofNat n) ∧ P (Rule.ofNat n).exch) : BoundFor P xs k m := by
  obtain ⟨len,distinct,size,unique⟩ := sizes
  refine from_pairs ⟨len,distinct,size,unique,?_,?_⟩ h
  · intro n hn
    apply combined_counts.inRange
    simp only [withExchanges,List.mem_append,List.mem_map,List.mem_filter] at hn ⊢
    rcases hn with a | ⟨i,⟨hi,b⟩,rfl⟩
    · exact .inl (subset n a)
    · exact .inr ⟨i,⟨subset i hi,b⟩,rfl⟩
  · exact fun n hn => combined_counts.exchangeOK n (subset n hn)

theorem BoundFor.add1121 {P : Rule → Prop}
    (h : ∀ n ∈ allRules, P (Rule.ofNat n) ∧ P (Rule.ofNat n).exch)
    (extraPair : P (Rule.ofNat 1121) ∧ P (Rule.ofNat 1121).exch) :
    BoundFor P augmented 336 652 := by
  apply from_pairs augmented_counts
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hn
  · exact extraPair
  · exact h n hn

/-- Fixed-grid halting reductions. -/
def Bound := BoundFor Universal

private theorem from_list {xs : List Nat} {k m : Nat} (hc : Counts xs k m)
    (proved : ∀ n ∈ xs, Universal (Rule.ofNat n)) : Bound xs k m :=
  from_pairs hc fun i hi => ⟨proved i hi,(proved i hi).exchange⟩

/-- The direct Rule 54 codes with their exchanges. -/
theorem rule54_bound : Bound extra 296 572 :=
  from_list direct_counts extra_rules

/-- The direct codes and towers alone give the standalone Rule 54 census.
This proof uses neither the intrinsic universality theorem nor Cook's compiler. -/
theorem census_bound : Bound (extra ++ rulesD) 322 624 := by
  apply from_list census_counts
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact extra_rules n h
  · exact all_towers54 n h

/-- The fixed three-cell Rule 54 detector suffices for all 650 numbered
rules, including the exchanges, with a single stamp and test per rule. -/
theorem three_grid_bound : BoundFor ThreeGrid allRules 335 650 :=
  BoundFor.all fun n hn => ⟨three_grid_rules n hn,(three_grid_rules n hn).exchange⟩

/-- Forgetting the number of probes gives the weak universality bound. -/
theorem unconditional_bound : Bound allRules 335 650 :=
  from_list combined_counts unconditional_rules

/-- Only the extra representative requires a separate reduction. -/
theorem extend (h : Universal (Rule.ofNat 1121)) : Bound augmented 336 652 := by
  apply from_list augmented_counts
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hn
  · exact h
  · exact unconditional_rules n hn

end CA.Weak
