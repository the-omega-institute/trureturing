/- GID: D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The first-order interior Poisson energy of the actual shifted xi quotient. -/

import D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
import D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder
import D5.S3.Zeros.Resolvent.ActualXiDictionary
import D5.S3.Zeros.Resolvent.XiNormalizedResolvent

/-! Poisson localization at the signed actual zeros with analytic multiplicity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 400000

namespace D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient

noncomputable section
open Complex Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
open D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
open D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder
open D5.S3.Zeros.Resolvent.XiSquareExteriorRemainder
open D5.S3.Zeros.Resolvent.XiNormalizedResolvent
open D5.S3.Zeros.Resolvent.ActualXiFoldedSpectrum
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open D5.S3.Zeros.ActualZeroGeometry D5.S3.Zeros.CompletedZeta
open D5.S3.Weil.ZetaBridge.ConvolutionSquareCriticalLine
open D5.S3.Weil.Scattering.FiniteScatteringCascade
open D5.S3.Analytic.OriginalHalfBinomialIntegral

private theorem actual_ordin_injective : Function.Injective
    (fun n : ℕ => (actualData.gamma n).re) := by
  intro j k hjk
  apply actualData.zero_injective
  apply Complex.ext
  · exact (rh_iff_nontrivial_zeros_on_line.mp riemannHypothesis _ (zetaZeroData_isNontrivial j)).trans
      (rh_iff_nontrivial_zeros_on_line.mp riemannHypothesis _ (zetaZeroData_isNontrivial k)).symm
  · simpa only [gamma_re] using hjk

private theorem actual_weight_summable (a : ℝ≥0) :
    Summable (fun n : ℕ => (actualData.multiplicity n : ℝ) *
      cauchyPDFReal 0 a (actualData.gamma n).re) := by
  apply Summable.of_nonneg_of_le (fun n => by rw [cauchyPDFReal_def]; positivity)
    (fun n => ?_) (actual_weighted_inverse_square_summable.mul_left (Real.pi⁻¹ * (a : ℝ)))
  rw [gamma_re, cauchyPDFReal_def, sub_zero]
  have h : 0 < (actualData.zero n).im ^ 2 := by
    linarith [actual_ordinate_sq_gt_one n]
  have hb : ((actualData.zero n).im ^ 2 + (a : ℝ) ^ 2)⁻¹ ≤ ((actualData.zero n).im ^ 2)⁻¹ :=
    (inv_le_inv₀ (by linarith [sq_nonneg (a : ℝ)]) h).2 (le_add_of_nonneg_right (sq_nonneg (a : ℝ)))
  rw [← inv_pow] at hb
  calc
    _ ≤ (actualData.multiplicity n : ℝ) * (Real.pi⁻¹ * (a : ℝ) *
      ((actualData.zero n).im)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem group_fibers (m : ℕ → ℕ) (f : ℕ → ℝ)
    (h₀ : ∀ n, 0 ≤ f n) (h₁ : ∀ n, f n ≤ 1) :
    (∏' k : Σ n : ℕ, Fin (m n), f k.1) = ∏' n : ℕ, f n ^ m n := by
  have hm : Multipliable (fun k : Σ n : ℕ, Fin (m n) => f k.1) :=
    multipliable_of_unit_interval (fun k => h₀ k.1) (fun k => h₁ k.1)
  have hs : (∏' k : Σ n : ℕ, Fin (m n), f k.1) =
      ∏' n : ℕ, ∏' _ : Fin (m n), f n :=
    Multipliable.tprod_sigma' (γ := fun n : ℕ => Fin (m n))
      (f := fun k : Σ n : ℕ, Fin (m n) => f k.1)
      (fun n => multipliable_of_unit_interval (fun _ => h₀ n) (fun _ => h₁ n)) hm
  refine hs.trans (tprod_congr fun n => ?_)
  rw [tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem grouped_product (m : ℕ → ℕ) (γ : ℕ → ℝ) (ε t : ℝ) (he : 0 < ε) :
    (∏' k : Σ n : ℕ, Fin (m n),
      (t - γ k.1) ^ 2 / ((t - γ k.1) ^ 2 + 4 * ε ^ 2)) =
    ∏' n : ℕ, (1 - deficit (m n) 1 ((t - γ n) / (2 * ε))) := by
  let f (n : ℕ) := (t - γ n) ^ 2 / ((t - γ n) ^ 2 + 4 * ε ^ 2)
  have h₀ (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have h₁ (n : ℕ) : f n ≤ 1 := by
    dsimp [f]
    apply (div_le_one (by positivity)).mpr
    linarith [sq_nonneg ε]
  calc
    _ = ∏' n : ℕ, f n ^ m n := group_fibers m f h₀ h₁
    _ = _ := tprod_congr fun n => by
      rw [deficit, sub_sub_cancel]
      have hbase : f n = 1 - 1 / (1 + ((t - γ n) / (2 * ε)) ^ 2) := by
        have hn : 0 < (t - γ n) ^ 2 + 4 * ε ^ 2 := by positivity
        have he' : 2 * ε ≠ 0 := by positivity
        have hden : 0 < 1 + ((t - γ n) / (2 * ε)) ^ 2 := by positivity
        dsimp [f]
        field_simp
        ring
      rw [hbase]


private theorem product_limit (a : ℝ≥0) (ha : 0 < a) :
    Tendsto (fun ε : ℝ => ε⁻¹ *
      (∫ t, 1 - ∏' k : repeatedIndex actualData,
        (t - (actualData.gamma k.1).re) ^ 2 /
          ((t - (actualData.gamma k.1).re) ^ 2 + 4 * ε ^ 2) ∂cauchyMeasure 0 a))
      (𝓝[>] 0)
      (𝓝 (2 * ∑' n : ℕ, cauchyPDFReal 0 a (actualData.gamma n).re *
        (2 * Real.pi * actualData.multiplicity n * b (actualData.multiplicity n)))) := by
  have hh := (poisson_deficit_first_order ha _ actual_ordin_injective
    actualData.multiplicity (actual_weight_summable a)).tendsto_at
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hs : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        ((show ContinuousAt (fun x : ℝ => 2 * x) 0 by fun_prop).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε he
      change 0 < ε at he
      exact mul_pos (by norm_num) he
  have hlim := (hh.comp hs).const_mul 2
  simp only [endpoint_deficit_mass] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε he
  change 0 < ε at he
  dsimp only [Function.comp_apply]
  have hprod (t : ℝ) := grouped_product actualData.multiplicity
    (fun n => (actualData.gamma n).re) ε t he
  have hi : (∫ t, 1 - ∏' k : repeatedIndex actualData,
      (t - (actualData.gamma k.1).re) ^ 2 /
        ((t - (actualData.gamma k.1).re) ^ 2 + 4 * ε ^ 2) ∂cauchyMeasure 0 a) =
      (∫ t, 1 - ∏' n : ℕ,
        (1 - deficit (actualData.multiplicity n) 1 ((t - (actualData.gamma n).re) / (2 * ε)))
        ∂cauchyMeasure 0 a) := by
    congr 1
    funext t
    exact congrArg (fun x : ℝ => 1 - x) (hprod t)
  rw [hi]
  have he' : ε ≠ 0 := he.ne'
  field_simp

private theorem center_logDeriv_zero : logDeriv xiReading (1 / 2 : ℂ) = 0 := by
  have h := xi_logDeriv_reflection (1 / 2 : ℂ)
  rw [show 1 - (1 / 2 : ℂ) = 1 / 2 by ring] at h
  linear_combination h / 2

private theorem anchor_hasSum (a : ℝ≥0) (ha : 0 < a) :
    HasSum (fun n : ℕ => Real.pi * ((actualData.multiplicity n : ℝ) *
      cauchyPDFReal 0 a (actualData.gamma n).re))
      (logDeriv xiReading ((1 / 2 : ℂ) + (a : ℝ))).re := by
  let s : ℂ := (1 / 2 : ℂ) + (a : ℝ)
  have hn : xiReading s ≠ 0 :=
    rh_iff_xi_right_half_plane.mp riemannHypothesis s (by
      dsimp [s]
      simp
      exact ha)
  have h := Complex.hasSum_re
    ((xi_reading_normalized_resolvent_hasSum actualData s hn).sub
      (xi_reading_normalized_resolvent_hasSum actualData (1 / 2 : ℂ) xi_center_nonzero))
  convert h using 1
  · funext n
    have hz := rh_iff_nontrivial_zeros_on_line.mp riemannHypothesis _ (zetaZeroData_isNontrivial n)
    change (actualData.zero n).re = 1 / 2 at hz
    have hγ := gamma_re n
    rw [hγ, cauchyPDFReal_def, sub_zero]
    simp only [← mul_sub, add_sub_add_right_eq_sub, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.sub_re, one_div, Complex.inv_re,
      Complex.normSq_apply, Complex.sub_im]
    dsimp [s]
    simp [hz]
    field_simp [Real.pi_ne_zero]
    ring
  · dsimp [s] at *
    rw [center_logDeriv_zero, Complex.zero_re]
    ring

private theorem anchor_limit (a : ℝ≥0) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (2 *
      (1 - (shiftedXiScattering (ε : ℂ) (I * (a : ℝ) + ε * I)).re)))
      (𝓝[>] 0)
      (𝓝 (4 * (logDeriv xiReading ((1 / 2 : ℂ) + (a : ℝ))).re)) := by
  let s : ℂ := (1 / 2 : ℂ) + (a : ℝ)
  have hn : xiReading s ≠ 0 := by
    by_cases ha : a = 0
    · simpa [s, ha] using xi_center_nonzero
    · exact rh_iff_xi_right_half_plane.mp riemannHypothesis s (by
        dsimp [s]
        simp
        exact pos_iff_ne_zero.mpr ha)
  have hinner : HasDerivAt (fun x : ℂ => s + 2 * x) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_add s
  have hden : HasDerivAt (fun x : ℂ => xiReading (s + 2 * x))
      (deriv xiReading s * 2) 0 := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      ((xi_reading_differentiable (s + 2 * (0 : ℂ))).hasDerivAt.comp 0 hinner)
  have hquot : HasDerivAt (fun x : ℂ => xiReading s / xiReading (s + 2 * x))
      (-2 * logDeriv xiReading s) 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (xiReading s)).div hden
      (by simpa only [mul_zero, add_zero] using hn)
    convert h using 1
    simp only [mul_zero, add_zero, zero_mul, zero_sub, logDeriv, Pi.div_apply]
    field_simp [hn]
  have hr : HasDerivAt (fun x : ℝ => (xiReading s / xiReading (s + 2 * (x : ℂ))).re)
      (-2 * (logDeriv xiReading s).re) 0 := by
    simpa [Complex.mul_re] using hquot.real_of_complex
  have hl := hr.tendsto_slope_zero_right.const_mul (-2)
  have hanchor (ε : ℝ) :
      shiftedXiScattering (ε : ℂ) (I * (a : ℝ) + ε * I) =
      xiReading s / xiReading (s + 2 * (ε : ℂ)) := by
    unfold shiftedXiScattering
    have h₁ : (1 / 2 : ℂ) - (ε : ℂ) - I * (I * (a : ℝ) + ε * I) = s := by
      dsimp [s]
      ring_nf
      simp [Complex.I_sq]
    have h₂ : (1 / 2 : ℂ) + (ε : ℂ) - I * (I * (a : ℝ) + ε * I) =
        s + 2 * (ε : ℂ) := by
      dsimp [s]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [h₁, h₂]
  convert hl using 1
  · funext ε
    rw [hanchor]
    simp only [zero_add, Complex.ofReal_zero, mul_zero, add_zero, div_self hn,
      Complex.one_re, smul_eq_mul]
    ring
  · congr 1
    dsimp [s]
    ring

/-- The center resolvent and the product deficit give the exact first-order coefficient
of the actual interior Poisson energy, including both signed ordinates and multiplicities. -/
theorem shifted_xi_interior_energy_first_order (a : ℝ≥0) :
    Tendsto (fun ε : ℝ => ε⁻¹ *
      (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) ((t : ℂ) + ε * I)‖ ^ 2
        ∂cauchyMeasure 0 a))
      (𝓝[>] 0)
      (𝓝 (4 * Real.pi * ∑' n : ℕ, (actualData.multiplicity n : ℝ) *
        (1 - b (actualData.multiplicity n)) * cauchyPDFReal 0 a (actualData.gamma n).re)) := by
  by_cases hz : a = 0
  · subst a
    simp only [cauchyMeasure_zero_scale, integral_dirac, Complex.ofReal_zero, zero_add,
      cauchyPDFReal_scale_zero, Pi.zero_apply, mul_zero, tsum_zero]
    have hu : Tendsto (fun ε : ℝ => ε⁻¹ * (2 *
        (1 - (shiftedXiScattering (ε : ℂ) (ε * I)).re))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [NNReal.coe_zero, Complex.ofReal_zero, mul_zero, zero_add, add_zero,
        center_logDeriv_zero, Complex.zero_re] using anchor_limit 0
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε he
      change 0 < ε at he
      positivity
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε he
      change 0 < ε at he
      let z := shiftedXiScattering (ε : ℂ) (ε * I)
      have hb : ‖z‖ < 1 := shifted_xi_scattering_norm_lt_one ε _ he (by simpa using he)
      have hs : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hi : ‖1 - z‖ ^ 2 = 2 * (1 - z.re) - (1 - ‖z‖ ^ 2) := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        ring
      exact mul_le_mul_of_nonneg_left (by rw [hi]; linarith) (inv_nonneg.mpr he.le)
  have ha : 0 < a := pos_iff_ne_zero.mpr hz
  let w (n : ℕ) := (actualData.multiplicity n : ℝ) * cauchyPDFReal 0 a (actualData.gamma n).re
  let v (n : ℕ) := w n * b (actualData.multiplicity n)
  have hw : Summable w := actual_weight_summable a
  have hw₀ (n : ℕ) : 0 ≤ w n := by
    dsimp [w]
    rw [cauchyPDFReal_def]
    positivity
  have hv : Summable v :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hw₀ n) (b_nonneg _))
      (fun n => mul_le_of_le_one_right (hw₀ n) (b_le_one _)) hw
  have ha' : (logDeriv xiReading ((1 / 2 : ℂ) + (a : ℝ))).re = Real.pi * ∑' n, w n := by
    rw [← (anchor_hasSum a ha).tsum_eq, tsum_mul_left]
  have hb' : (∑' n : ℕ, cauchyPDFReal 0 a (actualData.gamma n).re *
      (2 * Real.pi * actualData.multiplicity n * b (actualData.multiplicity n))) =
      2 * Real.pi * ∑' n, v n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [v, w]
    ring
  have hc : (∑' n, w n) - (∑' n, v n) =
      ∑' n : ℕ, (actualData.multiplicity n : ℝ) *
        (1 - b (actualData.multiplicity n)) * cauchyPDFReal 0 a (actualData.gamma n).re := by
    rw [← hw.tsum_sub hv]
    apply tsum_congr
    intro n
    dsimp [v, w]
    ring
  have hl := (anchor_limit a).sub (product_limit a ha)
  let E (ε : ℝ) := ε⁻¹ * (∫ t : ℝ,
    ‖1 - shiftedXiScattering (ε : ℂ) ((t : ℂ) + ε * I)‖ ^ 2 ∂cauchyMeasure 0 a)
  have hl' : Tendsto E (𝓝[>] 0) (𝓝 (4 * (logDeriv xiReading ((1 / 2 : ℂ) + (a : ℝ))).re -
    2 * ∑' n : ℕ, cauchyPDFReal 0 a (actualData.gamma n).re *
      (2 * Real.pi * actualData.multiplicity n * b (actualData.multiplicity n)))) := hl.congr' (by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε he
    change 0 < ε at he
    dsimp [E]
    rw [shifted_xi_interior_energy ε he a ha]
    ring)
  rw [ha', hb'] at hl'
  have heq : 4 * (Real.pi * ∑' n, w n) - 2 * (2 * Real.pi * ∑' n, v n) =
      4 * Real.pi * ((∑' n, w n) - (∑' n, v n)) := by ring
  rw [heq, hc] at hl'
  exact hl'

#print axioms shifted_xi_interior_energy_first_order

end

end D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient
