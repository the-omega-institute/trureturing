/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor, mathlib/module/Mathlib.Analysis.SpecialFunctions.Gamma.Beta]
   utility: none
   digest: Determine higher finite-gap corrections and the signed sixth-order remainder. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
import D5.S3.Analytic.HypergeometricShiftTuran.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration

/-! The scalar half-line integral for higher finite-gap corrections. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators Interval
open D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass (integral_deficit weighted_exp_ae_pos weighted_exp_deficit)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (normalizedGamma_integral positiveExponential_first_moment
    positiveExponential_integrable_id)
open D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass depthRemainder_difference depthRemainder_bound
    integrable_depthRemainder depthWeightedMass depthQuadraticDefect depthQuadraticDefect_eq_integral)
open D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError (gapDefect)
open D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation (nodeFactor)
open D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
  (cubicGapMass cubicGapMass_eq_fractional_moment)
open D5.S3.Analytic.HypergeometricShiftTuran.Defs (gamma_five_halves)

private noncomputable def deficit (t u : ℝ) : ℝ :=
  1 - Real.exp (-t / u ^ 2)

private theorem deficit_nonneg {t u : ℝ} (ht : 0 ≤ t) : 0 ≤ deficit t u :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg u)))

private theorem deficit_le_cauchy {t u : ℝ} (hu : 0 < u) :
    deficit t u ≤ (1 + t) * (1 + u ^ 2)⁻¹ := by
  have h₁ : deficit t u ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have h₂ : deficit t u * u ^ 2 ≤ t := by
    apply (le_div_iff₀ (sq_pos_of_pos hu)).mp
    unfold deficit
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(t / u ^ 2))]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)]
  linear_combination h₁ + h₂

private theorem deficit_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (deficit t) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.const_mul (1 + t)).integrableOn.mono' ?_ ?_
  · have hm : Measurable (deficit t) := by unfold deficit; fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (deficit_nonneg ht)]
    exact deficit_le_cauchy hu

private theorem weighted_integral_deficit (n : ℕ) (y : ℝ) :
    (∫ u : ℝ in Ioi 0, ∫ t in Ioc 0 y, (y - t) ^ n * deficit t u) =
      ∫ t : ℝ in Ioc 0 y, (y - t) ^ n * √(Real.pi * t) := by
  let mt := (volume : Measure ℝ).restrict (Ioc 0 y)
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun tu => (y - tu.1) ^ n * deficit tu.1 tu.2
  have hfmeas : Measurable f := by unfold f deficit; fun_prop
  have hval : ∀ᵐ t ∂mt, (∫ u, f (t, u) ∂mu) = (y - t) ^ n * √(Real.pi * t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    change (∫ u in Ioi (0 : ℝ), (y - t) ^ n * deficit t u) = _
    rw [integral_const_mul]
    exact congrArg ((y - t) ^ n * ·) (integral_deficit t ht.1.le)
  have hnorm : ∀ᵐ t ∂mt, (∫ u, ‖f (t, u)‖ ∂mu) = (y - t) ^ n * √(Real.pi * t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc, hval] with t ht h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun u =>
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n)
        (deficit_nonneg ht.1.le)))
  have hcont : Continuous (fun t : ℝ => (y - t) ^ n * √(Real.pi * t)) := by fun_prop
  have hg : Integrable (fun t : ℝ => (y - t) ^ n * √(Real.pi * t)) mt :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : Integrable f (mt.prod mu) := by
    refine (integrable_prod_iff hfmeas.aestronglyMeasurable).mpr
      ⟨?_, hg.congr (Filter.EventuallyEq.symm hnorm)⟩
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact (deficit_integrable ht.1.le).const_mul ((y - t) ^ n)
  change (∫ u, ∫ t, f (t, u) ∂mt ∂mu) = _
  rw [← integral_integral_swap hf]
  exact integral_congr_ae hval

private theorem unit_beta_integral (n : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..1, t ^ (1 / 2 : ℝ) * (1 - t) ^ n) =
      Real.Gamma (3 / 2) * n.factorial / Real.Gamma ((n : ℝ) + 5 / 2) := by
  let F : ℝ → ℝ := fun t => t ^ (1 / 2 : ℝ) * (1 - t) ^ n
  have hcast : (↑(∫ t in (0 : ℝ)..1, F t) : ℂ) =
      Complex.betaIntegral (↑(3 / 2 : ℝ)) (↑((n : ℝ) + 1)) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    unfold F
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
    have he : (↑(3 / 2 : ℝ) : ℂ) - 1 = ↑(1 / 2 : ℝ) := by
      norm_num
    rw [he, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right,
      Complex.ofReal_natCast, Complex.cpow_natCast]
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (↑(3 / 2 : ℝ) : ℂ)) (t := (↑((n : ℝ) + 1) : ℂ))
    (by rw [Complex.ofReal_re]; norm_num)
    (by rw [Complex.ofReal_re]; positivity)
  rw [← hcast, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hgamma
  have hreal := Complex.ofReal_injective hgamma
  rw [Real.Gamma_nat_eq_factorial, show (3 / 2 : ℝ) + ((n : ℝ) + 1) =
    (n : ℝ) + 5 / 2 by ring] at hreal
  apply (eq_div_iff (Real.Gamma_pos_of_pos (by positivity)).ne').2
  change (∫ t in (0 : ℝ)..1, F t) * _ = _
  simpa only [mul_comm] using hreal.symm

private theorem scaled_beta_integral (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (∫ t : ℝ in Ioc 0 y, (y - t) ^ n * √(Real.pi * t)) =
      Real.pi * n.factorial / (2 * Real.Gamma ((n : ℝ) + 5 / 2)) *
        y ^ ((n : ℝ) + 3 / 2) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [Real.zero_rpow (by positivity : (n : ℝ) + 3 / 2 ≠ 0)]
  let F : ℝ → ℝ := fun t => (y - t) ^ n * √(Real.pi * t)
  have hsub := intervalIntegral.mul_integral_comp_mul_left
    (a := 0) (b := 1) (f := F) y
  rw [mul_zero, mul_one] at hsub
  change (∫ t : ℝ in Ioc 0 y, F t) = _
  rw [← intervalIntegral.integral_of_le hy.le, ← hsub]
  have hscale :
      (∫ t : ℝ in (0 : ℝ)..1, F (y * t)) =
        (y ^ n * √(Real.pi * y)) *
          ∫ t : ℝ in (0 : ℝ)..1, t ^ (1 / 2 : ℝ) * (1 - t) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    unfold F
    rw [show y - y * t = y * (1 - t) by ring, mul_pow,
      ← mul_assoc Real.pi y t, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * y),
      Real.sqrt_eq_rpow t]
    ring
  rw [hscale, unit_beta_integral, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_eq_rpow y]
  have hg : Real.Gamma (3 / 2) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hp : y ^ ((n : ℝ) + 3 / 2) = y * y ^ n * y ^ (1 / 2 : ℝ) := by
    rw [show (n : ℝ) + 3 / 2 = 1 + (n : ℝ) + 1 / 2 by ring,
      Real.rpow_add hy, Real.rpow_add hy, Real.rpow_one, Real.rpow_natCast]
  rw [hg, hp]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 5 / 2)).ne']
  nlinarith [Real.sq_sqrt Real.pi_nonneg]

private theorem exp_taylor_eval (n : ℕ) {y c : ℝ} (hy : 0 < y) :
    taylorWithinEval (fun t : ℝ => Real.exp (c * t)) n (uIcc 0 y) 0 y =
      ∑ j ∈ Finset.range (n + 1), (c * y) ^ j / (j.factorial : ℝ) := by
  have hd : UniqueDiffOn ℝ (uIcc (0 : ℝ) y) := uniqueDiffOn_uIcc hy.ne
  have hz : (0 : ℝ) ∈ uIcc 0 y := by simp [hy.le]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [taylorWithinEval_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      congr 1
      have hf : ContDiffAt ℝ (n + 1 : ℕ) (fun t : ℝ => Real.exp (c * t)) 0 := by
        fun_prop
      rw [iteratedDerivWithin_eq_iteratedDeriv hd hf hz, iteratedDeriv_exp_const_mul]
      simp only [mul_zero, Real.exp_zero, mul_one, sub_zero, smul_eq_mul, mul_pow]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv]
      ring

private theorem exp_taylor_integral (n : ℕ) {y c : ℝ} (hy : 0 < y) :
    Real.exp (c * y) - (∑ j ∈ Finset.range (n + 1), (c * y) ^ j / (j.factorial : ℝ)) =
      (c ^ (n + 1) / (n.factorial : ℝ)) *
        ∫ t : ℝ in (0 : ℝ)..y, (y - t) ^ n * Real.exp (c * t) := by
  have hf : ContDiffOn ℝ (n + 1 : ℕ) (fun t : ℝ => Real.exp (c * t)) (uIcc 0 y) := by
    fun_prop
  have hd : UniqueDiffOn ℝ (uIcc (0 : ℝ) y) := uniqueDiffOn_uIcc hy.ne
  rw [← exp_taylor_eval n hy, taylor_integral_remainder hf,
    ← intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le hy.le]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have hft : ContDiffAt ℝ (n + 1 : ℕ) (fun z : ℝ => Real.exp (c * z)) t := by
    fun_prop
  have hts : t ∈ uIcc (0 : ℝ) y := by
    rw [uIcc_of_le hy.le]
    exact ⟨ht.1.le, ht.2⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hd hft hts, iteratedDeriv_exp_const_mul]
  change (y - t) ^ n / (n.factorial : ℝ) * (c ^ (n + 1) * Real.exp (c * t)) = _
  ring

private noncomputable def scalarMoment (k : ℕ) (y : ℝ) : ℝ :=
  y ^ k / (k.factorial : ℝ)

private noncomputable def scalarRemainder (k : ℕ) (y u : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (u ^ 2) ^ k *
    (Real.exp (-y / u ^ 2) -
      ∑ j ∈ Finset.range k, (-y / u ^ 2) ^ j / (j.factorial : ℝ))

private theorem scalar_rem_succ_integral (n : ℕ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 < u) :
    scalarRemainder (n + 1) y u = (n.factorial : ℝ)⁻¹ *
      ∫ t : ℝ in (0 : ℝ)..y, (y - t) ^ n * Real.exp (-t / u ^ 2) := by
  rcases hy.eq_or_lt with rfl | hy
  · unfold scalarRemainder
    simp only [neg_zero, zero_div, Real.exp_zero, intervalIntegral.integral_same, mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  have harg (t : ℝ) : (-1 / u ^ 2 : ℝ) * t = -t / u ^ 2 := by ring
  have ht := exp_taylor_integral n (c := -1 / u ^ 2) hy
  simp_rw [harg] at ht
  have hcoeff : ((-1 : ℝ) ^ (n + 1)) * (u ^ 2) ^ (n + 1) *
      (-1 / u ^ 2) ^ (n + 1) = 1 := by
    rw [← mul_pow, ← mul_pow]
    have hprod : (-1 : ℝ) * u ^ 2 * (-1 / u ^ 2) = 1 := by
      field_simp [hu.ne']
      <;> ring
    rw [hprod, one_pow]
  unfold scalarRemainder
  rw [ht, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, hcoeff, one_mul]

private theorem scalarMoment_eq_integral (n : ℕ) (y : ℝ) :
    scalarMoment (n + 1) y = (n.factorial : ℝ)⁻¹ *
      ∫ t : ℝ in (0 : ℝ)..y, (y - t) ^ n := by
  rw [scalarMoment, intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t ^ n) y,
    sub_self, sub_zero, integral_pow]
  simp only [zero_pow (show n + 1 ≠ 0 by omega), sub_zero, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  <;> ring

private theorem scalar_subtracted_remainder (n : ℕ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 < u) :
    scalarMoment (n + 1) y - scalarRemainder (n + 1) y u =
      (n.factorial : ℝ)⁻¹ * ∫ t in Ioc 0 y, (y - t) ^ n * deficit t u := by
  have hp : Continuous (fun t : ℝ => (y - t) ^ n) := by fun_prop
  have he : Continuous (fun t : ℝ => (y - t) ^ n * Real.exp (-t / u ^ 2)) := by fun_prop
  rw [scalarMoment_eq_integral, scalar_rem_succ_integral n hy hu,
    ← mul_sub, ← intervalIntegral.integral_sub (hp.intervalIntegrable _ _)
      (he.intervalIntegrable _ _), ← intervalIntegral.integral_of_le hy]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold deficit
  ring

private theorem integrated_scalar_subtracted_remainder (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (4 / Real.pi) *
      (∫ u : ℝ in Ioi 0, scalarMoment (n + 1) y - scalarRemainder (n + 1) y u) =
      2 * y ^ ((n : ℝ) + 3 / 2) / Real.Gamma ((n : ℝ) + 5 / 2) := by
  have hrewrite :
      (∫ u : ℝ in Ioi 0, scalarMoment (n + 1) y - scalarRemainder (n + 1) y u) =
        (n.factorial : ℝ)⁻¹ * ∫ u : ℝ in Ioi 0, ∫ t in Ioc 0 y, (y - t) ^ n * deficit t u := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact scalar_subtracted_remainder n hy hu
  rw [hrewrite, weighted_integral_deficit, scaled_beta_integral n hy]
  field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 5 / 2)).ne']
  <;> ring


private theorem scalarRemainder_zero (y u : ℝ) :
    scalarRemainder 0 y u = Real.exp (-y / u ^ 2) := by
  simp [scalarRemainder]

private theorem scalarMoment_zero (y : ℝ) : scalarMoment 0 y = 1 := by
  simp [scalarMoment]

private theorem scalarRemainder_nonneg (k : ℕ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 < u) :
    0 ≤ scalarRemainder k y u := by
  cases k with
  | zero => rw [scalarRemainder_zero]; exact (Real.exp_pos _).le
  | succ n =>
    rw [scalar_rem_succ_integral n hy hu, intervalIntegral.integral_of_le hy]
    refine mul_nonneg (by positivity) ?_
    exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n) (Real.exp_pos _).le

private theorem scalarDefect_nonneg (k : ℕ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 < u) :
    0 ≤ scalarMoment k y - scalarRemainder k y u := by
  cases k with
  | zero =>
    rw [scalarMoment_zero, scalarRemainder_zero]
    exact deficit_nonneg hy
  | succ n =>
    rw [scalar_subtracted_remainder n hy hu]
    refine mul_nonneg (by positivity) ?_
    exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n) (deficit_nonneg ht.1.le)

private theorem scalar_adjacent (k : ℕ) (y : ℝ) {u : ℝ} (hu : 0 < u) :
    u ^ 2 * (scalarMoment k y - scalarRemainder k y u) = scalarRemainder (k + 1) y u := by
  unfold scalarMoment scalarRemainder
  simp only [Finset.sum_range_succ, pow_succ (-1 : ℝ) k, pow_succ (u ^ 2) k]
  have hc : (-1 : ℝ) ^ k * (u ^ 2) ^ k * (-y / u ^ 2) ^ k = y ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [hu.ne']
    <;> ring
  calc
    _ = u ^ 2 *
        (((-1 : ℝ) ^ k * (u ^ 2) ^ k * (-y / u ^ 2) ^ k) / (k.factorial : ℝ) -
          (-1 : ℝ) ^ k * (u ^ 2) ^ k *
            (Real.exp (-y / u ^ 2) -
              ∑ j ∈ Finset.range k, (-y / u ^ 2) ^ j / (j.factorial : ℝ))) := by rw [hc]
    _ = _ := by ring

private theorem scalarDefect_integrable (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun u : ℝ => scalarMoment k y - scalarRemainder k y u) (Ioi 0) := by
  let w := scalarMoment k y + scalarMoment (k + 1) y
  refine (integrable_inv_one_add_sq.const_mul w).integrableOn.mono' ?_ ?_
  · exact (show Measurable (fun u : ℝ => scalarMoment k y - scalarRemainder k y u) by
      unfold scalarRemainder
      fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hnn := scalarDefect_nonneg k hy (mem_Ioi.mp hu)
    rw [Real.norm_of_nonneg hnn, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)]
    have h1 := scalarRemainder_nonneg k hy (mem_Ioi.mp hu)
    have h2 := scalarDefect_nonneg (k + 1) hy (mem_Ioi.mp hu)
    have h3 := scalar_adjacent k y (mem_Ioi.mp hu)
    dsimp [w]
    nlinarith

private theorem integrated_scalar (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (4 / Real.pi) *
      (∫ u : ℝ in Ioi 0, scalarMoment k y - scalarRemainder k y u) =
      2 * y ^ ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2) := by
  cases k with
  | zero =>
    simp only [scalarMoment_zero, scalarRemainder_zero, Nat.cast_zero, zero_add]
    have hg : Real.Gamma (3 / 2) = √Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [integral_deficit y hy, hg]
    change (4 / Real.pi) * √(Real.pi * y) = 2 * y ^ (1 / 2 : ℝ) / (√Real.pi / 2)
    rw [Real.sqrt_mul Real.pi_nonneg, ← Real.sqrt_eq_rpow]
    have hp := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [Real.pi_ne_zero, hp]
    rw [Real.sq_sqrt Real.pi_nonneg]
    ring
  | succ n =>
    rw [Nat.cast_succ, show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring,
      show (n : ℝ) + 1 + 3 / 2 = (n : ℝ) + 5 / 2 by ring]
    exact integrated_scalar_subtracted_remainder n hy


private theorem integrated_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] (Y : Ω → ℝ) (hYm : Measurable Y) (hY : ∀ᵐ x ∂μ, 0 ≤ Y x)
    (k : ℕ) (hint : Integrable (fun x => Y x ^ ((k : ℝ) + 1 / 2)) μ) :
    (4 / Real.pi) *
      (∫ u : ℝ in Ioi 0, ∫ x, scalarMoment k (Y x) - scalarRemainder k (Y x) u ∂μ) =
      (2 / Real.Gamma ((k : ℝ) + 3 / 2)) * ∫ x, Y x ^ ((k : ℝ) + 1 / 2) ∂μ := by
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  let f : Ω × ℝ → ℝ := fun xu => scalarMoment k (Y xu.1) - scalarRemainder k (Y xu.1) xu.2
  let c := (Real.pi / 4) * (2 / Real.Gamma ((k : ℝ) + 3 / 2))
  have hfmeas : Measurable f := by
    unfold f scalarMoment scalarRemainder
    fun_prop
  have hval : ∀ᵐ x ∂μ, (∫ u, f (x, u) ∂mu) = c * Y x ^ ((k : ℝ) + 1 / 2) := by
    filter_upwards [hY] with x hx
    apply (mul_left_cancel₀ (by positivity : (4 / Real.pi : ℝ) ≠ 0))
    change (4 / Real.pi) *
      (∫ u : ℝ in Ioi 0, scalarMoment k (Y x) - scalarRemainder k (Y x) u) = _
    rw [integrated_scalar k hx]
    unfold c
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hnorm : ∀ᵐ x ∂μ, (∫ u, ‖f (x, u)‖ ∂mu) = c * Y x ^ ((k : ℝ) + 1 / 2) := by
    filter_upwards [hY, hval] with x hx h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact Real.norm_of_nonneg (scalarDefect_nonneg k hx (mem_Ioi.mp hu))
  have hf : Integrable f (μ.prod mu) := by
    refine (integrable_prod_iff hfmeas.aestronglyMeasurable).2
      ⟨?_, (hint.const_mul c).congr (Filter.EventuallyEq.symm hnorm)⟩
    filter_upwards [hY] with x hx
    exact scalarDefect_integrable k hx
  change (4 / Real.pi) * (∫ u, ∫ x, f (x, u) ∂μ ∂mu) = _
  rw [← integral_integral_swap hf, integral_congr_ae hval, integral_const_mul]
  unfold c
  field_simp [Real.pi_ne_zero]
  <;> ring


private theorem unit_exponential_rpow_integrable {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun t : ℝ => t ^ r) (expMeasure 1) := by
  apply Integrable.of_integral_ne_zero
  rw [show expMeasure 1 = gammaMeasure ((0 : ℕ) + 1) 1 by simp [expMeasure],
    normalizedGamma_integral]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
  have hg := Real.Gamma_eq_integral (show 0 < r + 1 by positivity)
  rw [add_sub_cancel_right] at hg
  rw [← hg]
  exact (Real.Gamma_pos_of_pos (by positivity)).ne'

private theorem weighted_exponential_rpow_integrable (n : ℕ) (a : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x : Fin (n + 1) → ℝ => (∑ i, a i * x i) ^ r)
      (Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) := by
  let μ := Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)
  let C := ∑ i, a i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => ha i
  have hcoord (i : Fin (n + 1)) : Integrable (fun x : Fin (n + 1) → ℝ => (x i) ^ r) μ :=
    (measurePreserving_eval (fun _ : Fin (n + 1) => expMeasure 1) i).integrable_comp_of_integrable
      (unit_exponential_rpow_integrable hr)
  have hg : Integrable (fun x : Fin (n + 1) → ℝ => C ^ r * ∑ i, (x i) ^ r) μ :=
    (integrable_finsetSum _ fun i _ => hcoord i).const_mul (C ^ r)
  refine hg.mono' (show Measurable (fun x : Fin (n + 1) → ℝ => (∑ i, a i * x i) ^ r) by
      fun_prop).aestronglyMeasurable ?_
  filter_upwards [weighted_exp_ae_pos n] with x hx
  obtain ⟨i, hi, hix⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hy0 : 0 ≤ ∑ j, a j * x j := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hx j).le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0 _)]
  have hmax : ∑ j, a j * x j ≤ C * x i := by
    dsimp [C]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hix j hj) (ha j)
  calc
    _ ≤ (C * x i) ^ r := Real.rpow_le_rpow hy0 hmax hr
    _ = C ^ r * (x i) ^ r := Real.mul_rpow hC (hx i).le
    _ ≤ C ^ r * ∑ j, (x j) ^ r :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun j _ => Real.rpow_nonneg (hx j).le _) hi) (Real.rpow_nonneg hC _)


private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- Independent unit-rate exponential coordinates for a nonempty gap vector. -/
noncomputable def gapLaw (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)

private instance (n : ℕ) : IsProbabilityMeasure (gapLaw n) := by
  unfold gapLaw
  infer_instance

/-- The random sum whose weights are the squared gaps. -/
noncomputable def gapVariable {n : ℕ} (p : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, (p i) ^ 2 * x i

private theorem gapVariable_ae_nonneg (n : ℕ) (p : Fin (n + 1) → ℝ) :
    ∀ᵐ x ∂gapLaw n, 0 ≤ gapVariable p x := by
  unfold gapLaw
  filter_upwards [weighted_exp_ae_pos n] with x hx
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx i).le

/-- The factorial-normalized integer moment of the squared-gap sum. -/
noncomputable def gapMoment (k n : ℕ) (p : Fin (n + 1) → ℝ) : ℝ :=
  ∫ x, scalarMoment k (gapVariable p x) ∂gapLaw n

private noncomputable def gapRemainder (k n : ℕ) (p : Fin (n + 1) → ℝ) (u : ℝ) : ℝ :=
  ∫ x, scalarRemainder k (gapVariable p x) u ∂gapLaw n

private theorem gapLaw_integrable_moment (k n : ℕ) (p : Fin (n + 1) → ℝ) :
    Integrable (fun x => scalarMoment k (gapVariable p x)) (gapLaw n) := by
  have h := weighted_exponential_rpow_integrable n (fun i => (p i) ^ 2)
    (fun i => sq_nonneg _) (r := k) (by positivity)
  have hpow : Integrable (fun x => gapVariable p x ^ k) (gapLaw n) := by
    simpa only [gapVariable, gapLaw, Real.rpow_natCast] using h
  exact hpow.div_const _

private theorem gapLaw_integrable_remainder (k n : ℕ) (p : Fin (n + 1) → ℝ)
    {u : ℝ} (hu : 0 < u) :
    Integrable (fun x => scalarRemainder k (gapVariable p x) u) (gapLaw n) := by
  refine (gapLaw_integrable_moment k n p).mono' ?_ ?_
  · exact (show Measurable (fun x => scalarRemainder k (gapVariable p x) u) by
      unfold scalarRemainder gapVariable
      fun_prop).aestronglyMeasurable
  · filter_upwards [gapVariable_ae_nonneg n p] with x hx
    rw [Real.norm_of_nonneg (scalarRemainder_nonneg k hx hu)]
    exact sub_nonneg.mp (scalarDefect_nonneg k hx hu)

private theorem gapRemainder_bounds (k n : ℕ) (p : Fin (n + 1) → ℝ)
    {u : ℝ} (hu : 0 < u) :
    0 ≤ gapRemainder k n p u ∧ gapRemainder k n p u ≤ gapMoment k n p := by
  unfold gapRemainder gapMoment
  constructor
  · exact integral_nonneg_of_ae ((gapVariable_ae_nonneg n p).mono
      (fun _ hx => scalarRemainder_nonneg k hx hu))
  · exact integral_mono_ae (gapLaw_integrable_remainder k n p hu)
      (gapLaw_integrable_moment k n p) ((gapVariable_ae_nonneg n p).mono
      (fun _ hx => sub_nonneg.mp (scalarDefect_nonneg k hx hu)))

private theorem gapRemainder_adjacent (k n : ℕ) (p : Fin (n + 1) → ℝ)
    {u : ℝ} (hu : 0 < u) :
    u ^ 2 * (gapMoment k n p - gapRemainder k n p u) = gapRemainder (k + 1) n p u := by
  unfold gapMoment gapRemainder
  rw [← integral_sub (gapLaw_integrable_moment k n p)
    (gapLaw_integrable_remainder k n p hu), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => scalar_adjacent k (gapVariable p x) hu)

private theorem gapRemainder_measurable (k n : ℕ) (p : Fin (n + 1) → ℝ) :
    Measurable (gapRemainder k n p) := by
  have h : Measurable (fun ux : ℝ × (Fin (n + 1) → ℝ) =>
      scalarRemainder k (gapVariable p ux.2) ux.1) := by
    unfold scalarRemainder gapVariable
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := gapLaw n)).measurable

private theorem gapDefect_integrable (k n : ℕ) (p : Fin (n + 1) → ℝ) :
    IntegrableOn (fun u => gapMoment k n p - gapRemainder k n p u) (Ioi 0) := by
  let c := gapMoment k n p + gapMoment (k + 1) n p
  refine (integrable_inv_one_add_sq.const_mul c).integrableOn.mono'
    ((measurable_const.sub (gapRemainder_measurable k n p)).aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  have h0 : 0 < u := mem_Ioi.mp hu
  obtain ⟨h1, h2⟩ := gapRemainder_bounds k n p h0
  have h3 := (gapRemainder_bounds (k + 1) n p h0).2
  have hg := gapRemainder_adjacent k n p h0
  rw [Real.norm_of_nonneg (sub_nonneg.mpr h2), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)]
  dsimp [c]
  nlinarith


private noncomputable def gapHalfIntegerMass (k n : ℕ) (p : Fin (n + 1) → ℝ) : ℝ :=
  (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), gapMoment k n p - gapRemainder k n p u

private theorem gapHalfIntegerMass_eq_moment (k n : ℕ) (p : Fin (n + 1) → ℝ) :
    gapHalfIntegerMass k n p =
      (2 / Real.Gamma ((k : ℝ) + 3 / 2)) *
        ∫ x, gapVariable p x ^ ((k : ℝ) + 1 / 2) ∂gapLaw n := by
  unfold gapHalfIntegerMass
  have hy : Measurable (gapVariable p) := by unfold gapVariable; fun_prop
  have hm := weighted_exponential_rpow_integrable n (fun i => (p i) ^ 2)
    (fun i => sq_nonneg _) (r := (k : ℝ) + 1 / 2) (by positivity)
  have h := integrated_expectation (gapLaw n) (gapVariable p) hy
    (gapVariable_ae_nonneg n p) k hm
  rw [← h]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  unfold gapMoment gapRemainder
  exact (integral_sub (gapLaw_integrable_moment k n p)
    (gapLaw_integrable_remainder k n p (mem_Ioi.mp hu))).symm

/-- The half-line mass of the product of the two normalized remainders. -/
noncomputable def higherRemainderMass (m k n : ℕ) (a : ℝ)
    (p : Fin (n + 1) → ℝ) : ℝ :=
  (4 / Real.pi) *
    ∫ u in Ioi (0 : ℝ), gapRemainder k n p u * depthRemainder m (n + k + 1) a (u ^ 2)

private theorem higherRemainder_integrable (m k n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : Fin (n + 1) → ℝ) :
    IntegrableOn (fun u => gapRemainder k n p u * depthRemainder m (n + k + 1) a (u ^ 2))
      (Ioi 0) := by
  have hR := integrable_depthRemainder m (n + k) ha
  refine (hR.const_mul (gapMoment k n p)).mono'
    ((gapRemainder_measurable k n p).aestronglyMeasurable.mul hR.aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  have h0 : 0 < u := mem_Ioi.mp hu
  have hR0 := (depthRemainder_bound m (n + k) ha (sq_pos_of_pos h0)).1
  obtain ⟨h1, h2⟩ := gapRemainder_bounds k n p h0
  rw [Real.norm_of_nonneg (mul_nonneg h1 hR0)]
  exact mul_le_mul_of_nonneg_right h2 hR0

private theorem higherRemainderMass_bounds (m k n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : Fin (n + 1) → ℝ) :
    0 ≤ higherRemainderMass m k n a p ∧
      higherRemainderMass m k n a p ≤ gapMoment k n p * depthRemainderMass m (n + k + 1) a := by
  have hR := integrable_depthRemainder m (n + k) ha
  have hH := higherRemainder_integrable m k n ha p
  unfold higherRemainderMass depthRemainderMass
  constructor
  · refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have h0 : 0 < u := mem_Ioi.mp hu
    exact mul_nonneg (gapRemainder_bounds k n p h0).1
      (depthRemainder_bound m (n + k) ha (sq_pos_of_pos h0)).1
  · have hi := integral_mono_ae hH (hR.const_mul (gapMoment k n p)) (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      have h0 : 0 < u := mem_Ioi.mp hu
      exact mul_le_mul_of_nonneg_right (gapRemainder_bounds k n p h0).2
        (depthRemainder_bound m (n + k) ha (sq_pos_of_pos h0)).1)
    rw [integral_const_mul] at hi
    simpa only [mul_left_comm (4 / Real.pi)] using
      mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 / Real.pi)

private theorem higherRemainderMass_recurrence (m k n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : Fin (n + 1) → ℝ) :
    higherRemainderMass m k n a p =
      gapMoment k n p * depthRemainderMass m (n + k + 1) a -
        depthRemainder m (n + k + 1) a 0 * gapHalfIntegerMass k n p +
        higherRemainderMass m (k + 1) n a p := by
  let c := depthRemainder m (n + k + 1) a 0
  let h := gapMoment k n p
  let H := gapRemainder k n p
  let H' := gapRemainder (k + 1) n p
  let R := fun u : ℝ => depthRemainder m (n + k + 1) a (u ^ 2)
  let T := fun u : ℝ => depthRemainder m (n + (k + 1) + 1) a (u ^ 2)
  have hR : IntegrableOn R (Ioi 0) := integrable_depthRemainder m (n + k) ha
  have hD : IntegrableOn (fun u => h - H u) (Ioi 0) := gapDefect_integrable k n p
  have hHR : IntegrableOn (fun u => H u * R u) (Ioi 0) := higherRemainder_integrable m k n ha p
  have hHT : IntegrableOn (fun u => H' u * T u) (Ioi 0) :=
    higherRemainder_integrable m (k + 1) n ha p
  have hp : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioi 0),
      H u * R u + c * (h - H u) = h * R u + H' u * T u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hd : c - R u = u ^ 2 * T u := by
      have he := depthRemainder_difference m (n + k + 1) ha (sq_nonneg u)
      simpa only [c, R, T, ← Nat.add_assoc] using he
    have hc : (c - R u) * (h - H u) = H' u * T u := calc
      _ = (u ^ 2 * (h - H u)) * T u := by rw [hd]; ring
      _ = _ := by rw [gapRemainder_adjacent k n p (mem_Ioi.mp hu)]
    linear_combination hc
  have hi := integral_congr_ae hp
  rw [integral_add hHR (hD.const_mul c), integral_add (hR.const_mul h) hHT,
    integral_const_mul, integral_const_mul] at hi
  change (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), H u * R u) =
    h * ((4 / Real.pi) * ∫ u in Ioi (0 : ℝ), R u) -
    c * ((4 / Real.pi) * ∫ u in Ioi (0 : ℝ), h - H u) +
    (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), H' u * T u)
  linear_combination (4 / Real.pi) * hi


private theorem gapMoment_zero (n : ℕ) (p : Fin (n + 1) → ℝ) :
    gapMoment 0 n p = 1 := by
  simp [gapMoment, scalarMoment_zero]

private theorem gapRemainder_zero (n : ℕ) (p : Fin (n + 1) → ℝ)
    {u : ℝ} (hu : 0 < u) :
    gapRemainder 0 n p u = nodeFactor p u := by
  have h := weighted_exp_deficit n p hu
  change (∫ x, 1 - Real.exp (-gapVariable p x / u ^ 2) ∂gapLaw n) = gapDefect p u at h
  have hexp : Integrable (fun x => Real.exp (-gapVariable p x / u ^ 2)) (gapLaw n) := by
    simpa only [scalarRemainder_zero] using gapLaw_integrable_remainder 0 n p hu
  rw [integral_sub (integrable_const 1) hexp] at h
  have hone : (∫ _ : Fin (n + 1) → ℝ, (1 : ℝ) ∂gapLaw n) = 1 := by simp
  rw [hone, gapDefect] at h
  rw [gapRemainder]
  simp_rw [scalarRemainder_zero]
  linarith only [h]

private theorem gapMoment_one (n : ℕ) (p : Fin (n + 1) → ℝ) :
    gapMoment 1 n p = ∑ i, (p i) ^ 2 := by
  unfold gapMoment scalarMoment gapVariable
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hp (i : Fin (n + 1)) :
      MeasurePreserving (fun x : Fin (n + 1) → ℝ => x i) (gapLaw n) (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin (n + 1) => expMeasure 1) i
  have hi (i : Fin (n + 1)) :
      Integrable (fun x : Fin (n + 1) → ℝ => x i) (gapLaw n) :=
    (hp i).integrable_comp_of_integrable positiveExponential_integrable_id
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul ((p i) ^ 2))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  have h := integral_map (μ := gapLaw n) (hp i).measurable.aemeasurable
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [(hp i).map_eq, positiveExponential_first_moment] at h
  rw [← h, mul_one]

private theorem gapHalfIntegerMass_one (n : ℕ) (p : Fin (n + 1) → ℝ) :
    gapHalfIntegerMass 1 n p = cubicGapMass p := by
  rw [gapHalfIntegerMass_eq_moment, cubicGapMass_eq_fractional_moment n p]
  norm_num only [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num, gapVariable, gapLaw]
  rw [gamma_five_halves]
  field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
  <;> ring

private theorem higherRemainderMass_zero (m n : ℕ) (a : ℝ) (p : Fin (n + 1) → ℝ) :
    higherRemainderMass m 0 n a p = depthWeightedMass m (n + 1) a p := by
  unfold higherRemainderMass depthWeightedMass
  simp only [Nat.add_zero]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  rw [gapRemainder_zero n p (mem_Ioi.mp hu)]

private theorem higherRemainderMass_one (m n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : Fin (n + 1) → ℝ) :
    higherRemainderMass m 1 n a p = depthQuadraticDefect m a p := by
  rw [depthQuadraticDefect_eq_integral m n ha p]
  unfold higherRemainderMass
  simp only [Nat.add_assoc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  have h := gapRemainder_adjacent 0 n p (mem_Ioi.mp hu)
  rw [gapMoment_zero, gapRemainder_zero n p (mem_Ioi.mp hu), Nat.zero_add] at h
  rw [← h, gapDefect]
  ring

private theorem higherRemainderMass_two (m n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : Fin (n + 1) → ℝ) :
    higherRemainderMass m 2 n a p =
      depthRemainder m (n + 2) a 0 * cubicGapMass p -
        (depthRemainderMass m (n + 2) a * (∑ i, (p i) ^ 2) - depthQuadraticDefect m a p) := by
  have h := higherRemainderMass_recurrence m 1 n ha p
  rw [higherRemainderMass_one m n ha p, gapMoment_one, gapHalfIntegerMass_one] at h
  linear_combination -h


private theorem unit_exponential_square : (∫ x : ℝ, x ^ 2 ∂expMeasure 1) = 2 := by
  rw [show expMeasure 1 = gammaMeasure ((0 : ℕ) + 1) 1 by simp [expMeasure],
    normalizedGamma_integral]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
  have hg := Real.Gamma_eq_integral (show (0 : ℝ) < 3 by norm_num)
  simp_rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] at hg
  rw [← hg]
  norm_num [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

private theorem gap_coordinate_mixed_moment (n : ℕ) (i j : Fin (n + 1)) :
    (∫ x : Fin (n + 1) → ℝ, x i * x j ∂gapLaw n) = 1 + if i = j then 1 else 0 := by
  classical
  have hp (i : Fin (n + 1)) :
      MeasurePreserving (fun x : Fin (n + 1) → ℝ => x i) (gapLaw n) (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin (n + 1) => expMeasure 1) i
  by_cases he : i = j
  · subst j
    have h := integral_map (μ := gapLaw n) (hp i).measurable.aemeasurable
      (f := fun x : ℝ => x ^ 2) ((continuous_id.pow 2).aestronglyMeasurable)
    rw [(hp i).map_eq, unit_exponential_square] at h
    simpa [pow_two, one_add_one_eq_two] using h.symm
  · have hfirst (k : Fin (n + 1)) : (∫ x : Fin (n + 1) → ℝ, x k ∂gapLaw n) = 1 := by
      have h := integral_map (μ := gapLaw n) (hp k).measurable.aemeasurable
        (f := fun x : ℝ => x) aestronglyMeasurable_id
      rw [(hp k).map_eq, positiveExponential_first_moment] at h
      exact h.symm
    have hI : iIndepFun (fun i (x : Fin (n + 1) → ℝ) => x i) (gapLaw n) :=
      iIndepFun_pi (X := fun _ => fun x : ℝ => x) (fun _ => aemeasurable_id)
    have h := (hI.indepFun he).integral_mul_eq_mul_integral
      ((hp i).measurable.aestronglyMeasurable) ((hp j).measurable.aestronglyMeasurable)
    simpa only [Pi.mul_apply, hfirst i, hfirst j, ite_eq_right he, add_zero, one_mul] using h

private theorem gap_coordinate_mixed_integrable (n : ℕ) (i j : Fin (n + 1)) :
    Integrable (fun x : Fin (n + 1) → ℝ => x i * x j) (gapLaw n) := by
  have hp (i : Fin (n + 1)) :
      MeasurePreserving (fun x : Fin (n + 1) → ℝ => x i) (gapLaw n) (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin (n + 1) => expMeasure 1) i
  have hSq (i : Fin (n + 1)) :
      Integrable (fun x : Fin (n + 1) → ℝ => x i ^ 2) (gapLaw n) := by
    have hTwo : Integrable (fun x : ℝ => x ^ 2) (expMeasure 1) :=
      Integrable.of_integral_ne_zero (by rw [unit_exponential_square]; norm_num)
    exact (hp i).integrable_comp_of_integrable hTwo
  refine (((hSq i).add (hSq j)).div_const (2 : ℝ)).mono' ?_ ?_
  · exact ((hp i).measurable.mul (hp j).measurable).aestronglyMeasurable
  · have hx : ∀ᵐ x ∂gapLaw n, ∀ k, 0 < x k := weighted_exp_ae_pos n
    filter_upwards [hx] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hx i).le (hx j).le)]
    change x i * x j ≤ (x i ^ 2 + x j ^ 2) / 2
    nlinarith [sq_nonneg (x i - x j)]

private theorem gapMoment_two (n : ℕ) (p : Fin (n + 1) → ℝ) :
    gapMoment 2 n p = ((∑ i, (p i) ^ 2) ^ 2 + ∑ i, (p i) ^ 4) / 2 := by
  classical
  let a := fun i => (p i) ^ 2
  have hform : (fun x : Fin (n + 1) → ℝ => (∑ i, a i * x i) ^ 2) =
      fun x => ∑ i, ∑ j, (a i * a j) * (x i * x j) := by
    funext x
    rw [pow_two (∑ i, a i * x i), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hterm (i j : Fin (n + 1)) :
      Integrable (fun x : Fin (n + 1) → ℝ => (a i * a j) * (x i * x j)) (gapLaw n) :=
    (gap_coordinate_mixed_integrable n i j).const_mul _
  have hmoment : (∫ x, (∑ i, a i * x i) ^ 2 ∂gapLaw n) =
      ∑ i, ∑ j, a i * a j * (1 + if i = j then 1 else 0) := by
    rw [hform, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hterm i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hterm i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, gap_coordinate_mixed_moment]
  have hdiag (i : Fin (n + 1)) :
      (∑ j, a i * a j * (if i = j then (1 : ℝ) else 0)) = (p i) ^ 4 := by
    rw [Finset.sum_eq_single i]
    · simp [a]
      ring
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  unfold gapMoment scalarMoment
  simp only [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat]
  change (∫ x, (∑ i, a i * x i) ^ 2 / 2 ∂gapLaw n) =
    ((∑ i, a i) ^ 2 + ∑ i, (p i) ^ 4) / 2
  rw [integral_div, hmoment]
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hdiag]
  congr 1
  rw [pow_two (∑ i, a i), Finset.sum_mul]
  simp_rw [Finset.mul_sum]


/-- Higher corrections alternate between an integer moment and a half-integer moment. -/
theorem higher_gap_recurrence (m : ℕ) :
    let J := depthRemainderMass m
    ∀ (n : ℕ) {a : ℝ}, 0 < a → ∀ p : Fin (n + 1) → ℝ,
    higherRemainderMass m 0 n a p = depthWeightedMass m (n + 1) a p ∧
    ∀ k : ℕ,
      higherRemainderMass m k n a p =
        gapMoment k n p * J (n + k + 1) a -
          depthRemainder m (n + k + 1) a 0 *
            ((2 / Real.Gamma ((k : ℝ) + 3 / 2)) *
              ∫ x, gapVariable p x ^ ((k : ℝ) + 1 / 2) ∂gapLaw n) +
          higherRemainderMass m (k + 1) n a p ∧
      0 ≤ higherRemainderMass m (k + 1) n a p ∧
      higherRemainderMass m (k + 1) n a p ≤
        gapMoment (k + 1) n p * J (n + (k + 1) + 1) a := by
  dsimp only
  intro n a ha p
  refine ⟨higherRemainderMass_zero m n a p, fun k => ⟨?_, higherRemainderMass_bounds m (k + 1) n ha p⟩⟩
  rw [← gapHalfIntegerMass_eq_moment k n p]
  exact higherRemainderMass_recurrence m k n ha p

/-- The explicit quartic and quintic corrections to the cubic residual leave a nonnegative
sixth-order remainder. -/
theorem quartic_quintic_correction (m : ℕ) :
    let J := depthRemainderMass m
    ∀ (n : ℕ) {a : ℝ}, 0 < a → ∀ p : Fin (n + 1) → ℝ,
    let S := ∑ i, (p i) ^ 2
    let E := depthRemainder m (n + 2) a 0 * cubicGapMass p -
      (J (n + 2) a * S - depthQuadraticDefect m a p)
    let Q := ((S ^ 2 + ∑ i, (p i) ^ 4) / 2) * J (n + 3) a -
      depthRemainder m (n + 3) a 0 *
        ((16 / (15 * √Real.pi)) * ∫ x, gapVariable p x ^ (5 / 2 : ℝ) ∂gapLaw n)
    0 ≤ E - Q ∧ E - Q ≤ gapMoment 3 n p * J (n + 4) a := by
  dsimp only
  intro n a ha p
  obtain ⟨h, hb⟩ := (higher_gap_recurrence m n ha p).2 2
  have hcoef : (2 : ℝ) / Real.Gamma (7 / 2) = 16 / (15 * √Real.pi) := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), gamma_five_halves]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
    <;> ring
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] at h
  rw [gapMoment_two n p, hcoef] at h
  rw [← higherRemainderMass_two m n ha p]
  have hr : higherRemainderMass m 2 n a p -
      (((((∑ i, (p i) ^ 2) ^ 2 + ∑ i, (p i) ^ 4) / 2) *
        depthRemainderMass m (n + 3) a) -
        depthRemainder m (n + 3) a 0 *
          ((16 / (15 * √Real.pi)) * ∫ x, gapVariable p x ^ (5 / 2 : ℝ) ∂gapLaw n)) =
      higherRemainderMass m 3 n a p := by
    simpa only [Nat.reduceAdd, Nat.add_assoc] using sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))
  rw [hr]
  exact hb

end D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
