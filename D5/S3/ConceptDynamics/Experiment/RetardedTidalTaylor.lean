/- GID: D5/S3/ConceptDynamics/Experiment/RetardedTidalTaylor
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/RetardedTidalTaylor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed first-order retarded readout and a quadratic timing remainder. -/

import D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.NormNum

/-! A common timing shift preserves the signed first-order acquisition coefficient. -/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor

open RetardedTidalTiming

private theorem scalar_remainder (f : ℝ → ℝ) (a b bound : ℝ)
    (ha : DifferentiableAt ℝ f a) (hf : ContDiffOn ℝ 2 f (Set.uIcc a b))
    (hbound : ∀ x ∈ Set.uIcc a b, |iteratedDeriv 2 f x| ≤ bound) :
    |f b - f a - (b - a) * deriv f a| ≤ (b - a)^2 / 2 * bound := by
  by_cases heq : a = b
  · simp [heq]
  obtain ⟨x, hx, remainder⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) heq hf
  have firstDerivative : derivWithin f (Set.uIcc a b) a = deriv f a :=
    ha.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc heq a Set.left_mem_uIcc)
  have linear : taylorWithinEval f 1 (Set.uIcc a b) a b =
      f a + (b - a) * deriv f a := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ]
    norm_num [taylor_within_zero_eval, iteratedDerivWithin_one, firstDerivative, smul_eq_mul]
  rw [linear] at remainder
  have exactRemainder :
      f b - f a - (b - a) * deriv f a = (b - a)^2 / 2 * iteratedDeriv 2 f x := by
    norm_num at remainder
    linarith only [remainder]
  rw [exactRemainder, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b - a)^2 / 2)]
  exact mul_le_mul_of_nonneg_left (hbound x (Set.uIoo_subset_uIcc_self hx)) (by positivity)

/-- The source derivative is integrated and filtered with its original signed coefficients.
The local second-derivative envelope controls the residual of that linear response. -/
theorem common_shift_remainder {Y J : Type*} [MeasurableSpace Y] [Fintype J]
    (μ : Measure Y) (pathWeight travel envelope : Y → ℝ) (tap lag : J → ℝ)
    (gain : ℝ) (source : Y → ℝ → ℝ) (time shift : ℝ)
    (weight_nonneg : ∀ᵐ y ∂μ, 0 ≤ pathWeight y)
    (curvature : ∀ᵐ y ∂μ, ∀ j,
      DifferentiableAt ℝ (source y) (time - lag j - travel y) ∧
      ContDiffOn ℝ 2 (source y)
        (Set.uIcc (time - lag j - travel y) (time + shift - lag j - travel y)) ∧
      ∀ s ∈ Set.uIcc (time - lag j - travel y) (time + shift - lag j - travel y),
        |iteratedDeriv 2 (source y) s| ≤ envelope y)
    (reference_integrable : ∀ j,
      Integrable (fun y => pathWeight y * source y (time - lag j - travel y)) μ)
    (shifted_integrable : ∀ j,
      Integrable (fun y => pathWeight y * source y (time + shift - lag j - travel y)) μ)
    (slope_integrable : ∀ j,
      Integrable (fun y => pathWeight y * deriv (source y) (time - lag j - travel y)) μ)
    (envelope_integrable : Integrable (fun y => pathWeight y * envelope y) μ) :
    |readout μ pathWeight travel tap lag gain source (time + shift) -
        readout μ pathWeight travel tap lag gain source time -
        shift * readout μ pathWeight travel tap lag gain (fun y => deriv (source y)) time| ≤
      |gain| * (∑ j, |tap j|) * (shift^2 / 2 * ∫ y, pathWeight y * envelope y ∂μ) := by
  let reference (j : J) := ∫ y, pathWeight y * source y (time - lag j - travel y) ∂μ
  let shifted (j : J) := ∫ y, pathWeight y * source y (time + shift - lag j - travel y) ∂μ
  let slope (j : J) := ∫ y, pathWeight y * deriv (source y) (time - lag j - travel y) ∂μ
  let residual j := shifted j - reference j - shift * slope j
  let budget := shift^2 / 2 * ∫ y, pathWeight y * envelope y ∂μ
  have single (j : J) : |residual j| ≤ budget := by
    change |shifted j - reference j - shift * slope j| ≤ budget
    dsimp only [shifted, reference, slope, budget]
    rw [← integral_sub' (shifted_integrable j) (reference_integrable j),
      ← integral_const_mul shift, ← integral_sub
        ((shifted_integrable j).sub (reference_integrable j))
        ((slope_integrable j).const_mul shift),
      ← Real.norm_eq_abs, ← integral_const_mul (shift^2 / 2)]
    apply norm_integral_le_of_norm_le (envelope_integrable.const_mul _)
    filter_upwards [weight_nonneg, curvature] with y hweight hcurv
    let a := time - lag j - travel y
    let b := time + shift - lag j - travel y
    have difference : b - a = shift := by dsimp [a, b]; ring
    have key := scalar_remainder (source y) a b (envelope y)
      (hcurv j).1 (hcurv j).2.1 (hcurv j).2.2
    rw [difference] at key
    change ‖pathWeight y * source y b - pathWeight y * source y a -
      shift * (pathWeight y * deriv (source y) a)‖ ≤ shift^2 / 2 * (pathWeight y * envelope y)
    rw [show pathWeight y * source y b - pathWeight y * source y a -
      shift * (pathWeight y * deriv (source y) a) =
      pathWeight y * (source y b - source y a - shift * deriv (source y) a) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hweight]
    calc
      _ ≤ pathWeight y * (shift^2 / 2 * envelope y) := mul_le_mul_of_nonneg_left key hweight
      _ = _ := by ring
  have sum_residual :
      (∑ j, tap j * residual j) = (∑ j, tap j * shifted j) -
        (∑ j, tap j * reference j) - shift * (∑ j, tap j * slope j) := by
    simp only [residual, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  change |gain * (∑ j, tap j * shifted j) - gain * (∑ j, tap j * reference j) -
    shift * (gain * (∑ j, tap j * slope j))| ≤ |gain| * (∑ j, |tap j|) * budget
  rw [show gain * (∑ j, tap j * shifted j) - gain * (∑ j, tap j * reference j) -
      shift * (gain * (∑ j, tap j * slope j)) = gain * (∑ j, tap j * residual j) by
    rw [sum_residual]
    ring, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg gain)
  calc
    _ ≤ ∑ j, |tap j * residual j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |tap j| * budget := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (single j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

end D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor
