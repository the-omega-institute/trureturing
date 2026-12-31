/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/SingularConcentration
   generality: G
   mirror-B: none(waiver:Internal SingularConcentration definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/- A consumed scalar bridge for singular-value concentration. Persistent
source only, not yet elaborated or kernel checked. No spectral assumptions
are silently supplied by this lemma. -/

open scoped BigOperators
namespace PauliDirectGramDraft.SingularConcentration

/-- An elementary fourth-order discriminant for nonnegative finite data. -/
theorem rest_discriminant_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    0 ≤ (∑ i ∈ s, x i)^4 -
      2*(∑ i ∈ s, x i)^2*(∑ i ∈ s, (x i)^2) -
      (∑ i ∈ s, (x i)^2)^2 + 2*∑ i ∈ s, (x i)^4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
    have ht : (∑ i ∈ s, (x i)^2) ≤ (∑ i ∈ s, x i)^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg hxs
    have hrec := ih hxs
    have hextra : 0 ≤ 4*x a*((∑ i ∈ s, x i)+x a)*
        ((∑ i ∈ s, x i)^2-(∑ i ∈ s, (x i)^2)) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hxa) (add_nonneg hs hxa))
        (sub_nonneg.mpr ht)
    simp only [Finset.sum_insert ha]
    nlinarith

/-- If the remaining singular values sum to at most `m`, adjoining `m`
forces the second/fourth trace concentration inequality. -/
theorem second_square_le_twice_fourth {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (m : ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hm : ∑ i ∈ s, x i ≤ m) :
    (m^2 + ∑ i ∈ s, (x i)^2)^2 ≤
      2*(m^4 + ∑ i ∈ s, (x i)^4) := by
  have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx
  have ht : (∑ i ∈ s, (x i)^2) ≤ (∑ i ∈ s, x i)^2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg hx
  have hm0 : 0 ≤ m := le_trans hs hm
  have hms : 0 ≤ m^2-(∑ i ∈ s, x i)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (add_nonneg hm0 hs)]
  have hfactor : 0 ≤ m^2+(∑ i ∈ s, x i)^2-2*(∑ i ∈ s, (x i)^2) := by
    nlinarith
  have hextra := mul_nonneg hms hfactor
  have hdisc := rest_discriminant_nonneg s x hx
  nlinarith

/-- A finite nonnegative list concentrated at one entry has the reverse
second/fourth moment inequality. The distinguished entry need not be
assumed maximal. -/
theorem total_second_square_le_twice_fourth
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (k : ι)
    (hx : ∀ i, 0 ≤ x i) (hconcentrated : (∑ i, x i) ≤ 2 * x k) :
    (∑ i, (x i)^2)^2 ≤ 2 * ∑ i, (x i)^4 := by
  have hsplit := Finset.sum_erase_add Finset.univ x (Finset.mem_univ k)
  have hrest : (∑ i ∈ Finset.univ.erase k, x i) ≤ x k := by
    linarith
  have h := second_square_le_twice_fourth (Finset.univ.erase k) x (x k)
    (fun i _ => hx i) hrest
  have htwo : (x k)^2 + (∑ i ∈ Finset.univ.erase k, (x i)^2) =
      ∑ i, (x i)^2 := by
    simpa only [add_comm] using
      (Finset.sum_erase_add Finset.univ (fun i => (x i)^2) (Finset.mem_univ k))
  have hfour : (x k)^4 + (∑ i ∈ Finset.univ.erase k, (x i)^4) =
      ∑ i, (x i)^4 := by
    simpa only [add_comm] using
      (Finset.sum_erase_add Finset.univ (fun i => (x i)^4) (Finset.mem_univ k))
  simpa only [htwo, hfour] using h

/-- A strict fourth-moment gap excludes concentration at every entry. -/
theorem twice_entry_lt_total_of_fourth_gap
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hgap : 2 * ∑ i, (x i)^4 < (∑ i, (x i)^2)^2) (k : ι) :
    2 * x k < ∑ i, x i := by
  by_contra h
  have hc := total_second_square_le_twice_fourth x k hx (le_of_not_gt h)
  exact (not_le_of_gt hgap) hc

end PauliDirectGramDraft.SingularConcentration
