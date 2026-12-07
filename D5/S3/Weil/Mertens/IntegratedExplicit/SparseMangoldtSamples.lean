/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldtSamples
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldtSamples
   mirror-E: none(waiver:universal-approximation-estimate)
   anchors: []
   utility: none
   digest: Positive Fejér exactness controls the finite dyadic Mangoldt block error. -/

import D5.S3.Analytic.FejerFirstQuadrature
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# One-block quadrature for the rounded and truncated Mangoldt samples

The estimate accounts separately for uniform polynomial approximation on the
real block and the perturbation at the rounded, truncated observations.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples

open D5.S3.Analytic.FejerFirstQuadrature
open Finset MeasureTheory Polynomial Set
open scoped BigOperators Interval

/-- The window label uses the unrounded affine node at scale `2^j`. -/
def label (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  ((2 ^ j : ℕ) : ℝ) * node i

/-- Round to the nearest integer, with half-integers rounded upward. -/
def rounded (j : ℕ) (i : Fin (j + 1)) : ℕ :=
  ⌊label j i + 1 / 2⌋₊

/-- The finite observation, with both endpoints of the cutoff included. -/
def sample (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  (∑ n ∈ Finset.Icc 1 (2 * 2 ^ j * (j + 1) ^ 2),
    ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / (rounded j i : ℝ))) -
      (rounded j i : ℝ)

/-- The centered exponential sum on the positive real argument of the block. -/
def centered (x : ℝ) : ℝ :=
  (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / x)) - x

/-- The integrand after taking the scale factor out of the Mellin block. -/
def blockIntegrand (j : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (centered (((2 ^ j : ℕ) : ℝ) * t) : ℂ) * (t : ℂ) ^ (-s - 1)

/-- The rounded, truncated counterpart of the normalized block integrand. -/
def sampleIntegrand (j : ℕ) (s : ℂ) (i : Fin (j + 1)) : ℂ :=
  (sample j i : ℂ) * (node i : ℂ) ^ (-s - 1)

private def approximation (p q : ℝ[X]) (x : ℝ) : ℂ :=
  ((p.eval x : ℝ) : ℂ) + ((q.eval x : ℝ) : ℂ) * Complex.I

private theorem approximation_exact {m : ℕ} (hm : 0 < m) (p q : ℝ[X])
    (hp : p.degree < m) (hq : q.degree < m) :
    (∑ i : Fin m, (weight i : ℂ) * approximation p q (node i)) =
      ∫ t in (1 : ℝ)..2, approximation p q t := by
  have h := (fejer_first_exact hm).2.2
  have hp' : IntervalIntegrable (fun t : ℝ => ((p.eval t : ℝ) : ℂ)) volume 1 2 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hq' : IntervalIntegrable (fun t : ℝ => ((q.eval t : ℝ) : ℂ) * Complex.I) volume 1 2 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold approximation
  rw [intervalIntegral.integral_add hp' hq', intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  simp_rw [mul_add, sum_add_distrib, ← mul_assoc, ← Complex.ofReal_mul]
  rw [← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, h p hp, h q hq]

/-- A degree-at-most-`j` approximation with uniform error `E` and a
sample perturbation bounded by `R` give a normalized block error at most
`2 * E + R`. The perturbation compares the actual finite observation with
the centered infinite series at the unrounded node. -/
theorem sparse_mangoldt_block_error {j : ℕ} (_hj : 1 ≤ j) (s : ℂ)
    (p q : ℝ[X]) (hp : p.degree < (j + 1 : ℕ)) (hq : q.degree < (j + 1 : ℕ))
    (E R : ℝ)
    (hf : IntervalIntegrable (blockIntegrand j s) volume 1 2)
    (hApprox : ∀ t ∈ Icc (1 : ℝ) 2,
      ‖blockIntegrand j s t - (((p.eval t : ℝ) : ℂ) + ((q.eval t : ℝ) : ℂ) * Complex.I)‖ ≤ E)
    (hSample : ∀ i : Fin (j + 1),
      ‖sampleIntegrand j s i - blockIntegrand j s (node i)‖ ≤ R) :
    ‖(∑ i : Fin (j + 1), (weight i : ℂ) * sampleIntegrand j s i) -
      ∫ t in (1 : ℝ)..2, blockIntegrand j s t‖ ≤ 2 * E + R := by
  have hm : 0 < j + 1 := Nat.succ_pos _
  obtain ⟨hpos, hmass, _⟩ := fejer_first_exact hm
  have hnode (i : Fin (j + 1)) : node i ∈ Icc (1 : ℝ) 2 := by
    unfold node
    constructor
    · linarith [Real.neg_one_le_cos (Real.pi * ((i : ℝ) + 1 / 2) / ((j + 1 : ℕ) : ℝ))]
    · linarith [Real.cos_le_one (Real.pi * ((i : ℝ) + 1 / 2) / ((j + 1 : ℕ) : ℝ))]
  let P := approximation p q
  have hP : IntervalIntegrable P volume 1 2 :=
    Continuous.intervalIntegrable (by unfold P approximation; fun_prop) _ _
  have hIntegral : ‖∫ t in (1 : ℝ)..2, blockIntegrand j s t - P t‖ ≤ E := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (1 : ℝ)) (b := 2) (f := fun t => blockIntegrand j s t - P t)
      (fun t ht => hApprox t (by
        rw [← uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
        exact uIoc_subset_uIcc ht))
    norm_num at h
    exact h
  have hDiscrete :
      ‖∑ i : Fin (j + 1), (weight i : ℂ) * (sampleIntegrand j s i - P (node i))‖ ≤ R + E := by
    calc
      _ ≤ ∑ i : Fin (j + 1), ‖(weight i : ℂ) * (sampleIntegrand j s i - P (node i))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : Fin (j + 1), weight i * (R + E) := by
        apply sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos i)]
        apply mul_le_mul_of_nonneg_left _ (hpos i).le
        calc
          _ = ‖(sampleIntegrand j s i - blockIntegrand j s (node i)) +
              (blockIntegrand j s (node i) - P (node i))‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hSample i) (hApprox _ (hnode i)))
      _ = R + E := by rw [← sum_mul, hmass, one_mul]
  have hExact : (∑ i : Fin (j + 1), (weight i : ℂ) * P (node i)) =
      ∫ t in (1 : ℝ)..2, P t := approximation_exact hm p q hp hq
  have hDifference :
      (∑ i : Fin (j + 1), (weight i : ℂ) * sampleIntegrand j s i) -
        (∫ t in (1 : ℝ)..2, blockIntegrand j s t) =
      (∑ i : Fin (j + 1), (weight i : ℂ) * (sampleIntegrand j s i - P (node i))) -
        (∫ t in (1 : ℝ)..2, blockIntegrand j s t - P t) := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [intervalIntegral.integral_sub hf hP, hExact]
    abel
  rw [hDifference]
  exact (norm_sub_le _ _).trans (by linarith)

end D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
