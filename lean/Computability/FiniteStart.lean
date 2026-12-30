import Computability.Occurrence
import GateScene

/-! # Eventual origin observations on arbitrary lists of sites

The four finite-start predicates take arbitrary lists, including duplicates
and the empty list. Neither layout nor a valid encoded machine is required.
-/

namespace CA.Effective

open Primrec Gate

theorem draw_prim : Primrec₂ fun s (p : Point) => draw s p.1 p.2 := by
  have h : PrimrecRel fun (s : Sites) (p : Point) => p ∈ s :=
    Primrec.eq.exists_mem_list.of_eq fun s p => by simp
  exact h.decide

theorem dual_prim : Primrec₂ fun s (p : Point) => neg (draw s) p.1 p.2 :=
  Primrec.not.comp draw_prim

theorem origin_re (r stride : ℕ) :
    REPred fun s : Sites => ∃ t, run r (stride * t) (draw s) 0 0 = true :=
  point_re (Rule.ofNat r).ca draw draw_prim (0, 0) true stride

theorem dual_origin_re (r stride : ℕ) :
    REPred fun s : Sites => ∃ t, run r (stride * t) (neg (draw s)) 0 0 = false :=
  point_re (Rule.ofNat r).ca (fun s => neg (draw s)) dual_prim (0, 0) false stride

theorem any_tick_re (r : ℕ) :
    REPred fun s : Sites => ∃ t, run r t (draw s) 0 0 = true := by
  simpa using origin_re r 1

theorem dual_any_tick_re (r : ℕ) :
    REPred fun s : Sites => ∃ t, run r t (neg (draw s)) 0 0 = false := by
  simpa using dual_origin_re r 1

/-- The membership half of the proposed rule 453 completeness theorem. -/
theorem rule453_re :
    REPred (fun s : List (ℤ × ℤ) =>
      ∃ t : ℕ, iter (Rule.ofNat 453).ca.step t (draw s) 0 0 = true) :=
  any_tick_re 453

end CA.Effective
