/- GID: D5/S3/Analytic/GoldenTomography/OnePoleClockReplacements
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/OnePoleClockReplacements
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: A finite clock count guarantees scalar one-pole uniqueness under arbitrary replacements. -/

import OmegaBuild.Commands
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

compile_only_with_mathlib

set_option autoImplicit false

/-! # One-pole uniqueness with replaced readings -/

namespace D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements

open Polynomial

/-- Two scalar one-pole responses with free offsets coincide off their poles
if each fits all but `errors` readings and there are more than `2 + 2 * errors`
distinct clocks. The two sets of fitted readings may omit different clocks. -/
theorem response_eq_of_few_replaced_clocks
    {clocks goodLeft goodRight : Finset ℝ} {reading : ℝ → ℝ} {errors : ℕ}
    {a b p q r s : ℝ}
    (hleft : goodLeft ⊆ clocks) (hright : goodRight ⊆ clocks)
    (hcount : 2 + 2 * errors < clocks.card)
    (hleftCount : clocks.card ≤ goodLeft.card + errors)
    (hrightCount : clocks.card ≤ goodRight.card + errors)
    (hpoles : ∀ x ∈ clocks, x ≠ p ∧ x ≠ q)
    (hleftFit : ∀ x ∈ goodLeft, a + r / (x - p) = reading x)
    (hrightFit : ∀ x ∈ goodRight, b + s / (x - q) = reading x) :
    ∀ x : ℝ, x ≠ p → x ≠ q → a + r / (x - p) = b + s / (x - q) := by
  classical
  let numerator : ℝ[X] :=
    C (a - b) * ((X - C p) * (X - C q)) + (C r * (X - C q) - C s * (X - C p))
  have hdegree : numerator.natDegree ≤ 2 := by
    have hline (t u : ℝ) : (C t * (X - C u)).natDegree ≤ 1 := by
      calc
        _ ≤ (C t).natDegree + (X - C u).natDegree := natDegree_mul_le
        _ = 1 := by rw [natDegree_C, natDegree_X_sub_C, zero_add]
    have hquad : ((X - C p) * (X - C q)).natDegree ≤ 2 := by
      calc
        _ ≤ (X - C p).natDegree + (X - C q).natDegree := natDegree_mul_le
        _ = 2 := by simp only [natDegree_X_sub_C]
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using hquad))
    · exact (natDegree_sub_le_of_le (hline r q) (hline s p)).trans (by decide)
  have hclear (x : ℝ) (hx : x ≠ p) (hy : x ≠ q) :
      a + r / (x - p) = b + s / (x - q) ↔ numerator.eval x = 0 := by
    have hprod : (x - p) * (x - q) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
    have hmul : numerator.eval x =
        (a + r / (x - p) - (b + s / (x - q))) * ((x - p) * (x - q)) := by
      simp only [numerator, eval_add, eval_sub, eval_mul, eval_C, eval_X]
      field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hy]
      <;> ring
    rw [hmul, mul_eq_zero, or_iff_left hprod, sub_eq_zero]
  have hlarge : 2 < (goodLeft ∩ goodRight).card := by
    have hunion : (goodLeft ∪ goodRight).card ≤ clocks.card :=
      Finset.card_le_card (Finset.union_subset hleft hright)
    have hcard := Finset.card_union_add_card_inter goodLeft goodRight
    omega
  have hzero : numerator = 0 := by
    by_contra hnonzero
    have hroots : (goodLeft ∩ goodRight).val ⊆ numerator.roots := by
      intro x hx
      have hgood := Finset.mem_inter.mp (show x ∈ goodLeft ∩ goodRight from hx)
      have hn := hpoles x (hleft hgood.1)
      exact (mem_roots hnonzero).mpr ((hclear x hn.1 hn.2).mp
        ((hleftFit x hgood.1).trans (hrightFit x hgood.2).symm))
    have hbound := (card_le_degree_of_subset_roots hroots).trans hdegree
    omega
  intro x hx hy
  exact (hclear x hx hy).mpr (by simp [hzero])

end D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements
