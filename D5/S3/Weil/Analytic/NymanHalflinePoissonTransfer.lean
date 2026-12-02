/- GID: D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer
   generality: I
   mirror-B: D5/B/S3/Weil/Analytic/NymanHalflinePoissonTransfer
   mirror-E: none(waiver:proof-complete-analytic-transfer)
   anchors: []
   utility: none
   digest: Transfer the shifted-xi energy coefficient to the actual Nyman half-line residual and bound their difference. -/

import D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy
import D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
import D5.S3.Weil.Analytic.NymanCompletionFactorError
import D5.S3.Weil.Analytic.NymanMellinArithmetic
import D5.S3.Observer.Hilbert.NymanTailCentering

import D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer

open Complex Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology ComplexConjugate
open D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
open D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy
open D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Zeros.CompletedZeta
open D5.S3.Zeros.Symmetry.ZetaConjugationCovariance
open D5.S3.Zeros.GRH
open D5.S3.Weil.Scattering.FiniteScatteringCascade
open D5.S3.Weil.Analytic.NymanCompletionFactorError
open D5.S3.Observer.Hilbert.NymanTailCentering (squared_norm_integral)

noncomputable section

private def line (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I

private theorem line_norm_sq (t : ℝ) : ‖line t‖ ^ 2 = t ^ 2 + 1 / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [line, Complex.mul_re, Complex.mul_im]
  ring

private theorem scale_identity (t : ℝ) :
    cauchyPDFReal 0 (1 / 2 : ℝ≥0) t = (1 / (2 * Real.pi)) * (‖line t‖ ^ 2)⁻¹ := by
  rw [line_norm_sq, cauchyPDFReal_def]
  have h1 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h1, sub_zero]
  norm_num

private theorem change_energy (f : ℝ → ℂ) :
    (∫ t, ‖f t‖ ^ 2 ∂cauchyMeasure 0 (1 / 2 : ℝ≥0)) =
      ∫ t, ‖f t / line t‖ ^ 2 ∂(ENNReal.ofReal (1 / (2 * Real.pi)) • volume) := by
  rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0), integral_withDensity_eq_integral_toReal_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), ← integral_smul]
  · apply integral_congr_ae
    filter_upwards with t
    have hPDF : 0 ≤ cauchyPDFReal 0 (1 / 2 : ℝ≥0) t := by
      rw [scale_identity]
      positivity
    rw [cauchyPDF_def, ENNReal.toReal_ofReal hPDF, scale_identity,
      smul_eq_mul, norm_div, div_pow, div_eq_mul_inv]
    ring
  · exact (measurable_cauchyPDFReal _ _).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private theorem change_memLp (f : ℝ → ℂ) (hf : Continuous f)
    (h : MemLp f 2 (cauchyMeasure 0 (1 / 2 : ℝ≥0))) :
    MemLp (fun t => f t / line t) 2 (ENNReal.ofReal (1 / (2 * Real.pi)) • volume) := by
  have hline : ∀ t, line t ≠ 0 := by
    intro t h
    have hr := congrArg Complex.re h
    norm_num [line, Complex.mul_re] at hr
  have hcont : Continuous (fun t => f t / line t) :=
    hf.div (by unfold line; fun_prop) hline
  apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
  have hint := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 h
  have hMeas : Measurable (cauchyPDF 0 (1 / 2 : ℝ≥0)) :=
    (measurable_cauchyPDFReal _ _).ennreal_ofReal
  have hFinite : ∀ᵐ x ∂(volume : Measure ℝ), cauchyPDF 0 (1 / 2 : ℝ≥0) x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff_integrable_smul' hMeas hFinite] at hint
  have hπ : 0 < 1 / (2 * Real.pi) := by positivity
  have hV : Integrable (fun t => ‖f t / line t‖ ^ 2) (volume : Measure ℝ) := by
    have hscaled : Integrable (fun t => (1 / (2 * Real.pi)) * ‖f t / line t‖ ^ 2)
        (volume : Measure ℝ) := by
      refine hint.congr ?_
      filter_upwards with t
      have hPDF : 0 ≤ cauchyPDFReal 0 (1 / 2 : ℝ≥0) t := by
        rw [scale_identity]
        positivity
      rw [cauchyPDF_def, ENNReal.toReal_ofReal hPDF, scale_identity,
        smul_eq_mul, norm_div, div_pow, div_eq_mul_inv]
      ring
    simpa [← mul_assoc, inv_mul_cancel₀ hπ.ne'] using
      hscaled.const_mul (1 / (2 * Real.pi))⁻¹
  exact hV.smul_measure ENNReal.ofReal_ne_top

private theorem energy_sub_le {E : Type*} [SeminormedAddCommGroup E] (f g : E) :
    |‖f‖ ^ 2 - ‖g‖ ^ 2| ≤ ‖f - g‖ * (2 * ‖g‖ + ‖f - g‖) := by
  have hf : ‖f‖ ≤ ‖f - g‖ + ‖g‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f - g) g
  calc
    _ = |‖f‖ - ‖g‖| * (‖f‖ + ‖g‖) := by
      rw [show ‖f‖ ^ 2 - ‖g‖ ^ 2 = (‖f‖ - ‖g‖) * (‖f‖ + ‖g‖) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f‖ + ‖g‖)]
    _ ≤ ‖f - g‖ * (2 * ‖g‖ + ‖f - g‖) :=
      mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith) (by positivity) (by positivity)

private noncomputable def point (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

private theorem identify_scattering (e k t : ℝ) :
    shiftedXiScattering (e : ℂ) ((t : ℂ) + ((k * e : ℝ) : ℂ) * I) =
      conj (xiReading (point (1 / 2 - (1 - k) * e) t) /
        xiReading (point (1 / 2 + (1 + k) * e) t)) := by
  unfold shiftedXiScattering
  simp only [map_div₀, ← xi_reading_conj]
  congr 2 <;> apply Complex.ext <;>
    simp [point, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] <;> ring

private noncomputable def completion (s : ℂ) : ℂ :=
  s * (s - 1) * Complex.Gammaℝ s * (1 / 2)

private theorem xi_mul_zeta {s : ℂ} (hRe : 0 < s.re) (hs₁ : s ≠ 1) :
    xiReading s = completion s * riemannZeta s := by
  have hs₀ : s ≠ 0 := by
    intro hs
    simp [hs] at hRe
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hRe
  rw [xi_reading_eq_completed_zeta hs₀ hs₁, completedZetaReading, completion,
    riemannZeta_def_of_ne_zero hs₀]
  field_simp

private theorem scalar_error (Alo Ahi zlo zhi s₀ slo : ℂ)
    (hlo : Alo ≠ 0) (hhi : Ahi ≠ 0) (hz : zhi ≠ 0)
    (h₀ : s₀ ≠ 0) (hl : slo ≠ 0) :
    (1 / s₀ - zlo / (slo * zhi)) -
        (1 - (Alo * zlo) / (Ahi * zhi)) / s₀ =
      -((Alo * zlo) / (Ahi * zhi)) * ((Ahi / Alo * (s₀ / slo) - 1) / s₀) := by
  field_simp
  ring

private def low (e k t : ℝ) : ℂ := point (1 / 2 - (1 - k) * e) t
private def high (e k t : ℝ) : ℂ := point (1 / 2 + (1 + k) * e) t
private def z (e k t : ℝ) : ℂ := (t : ℂ) + ((k * e : ℝ) : ℂ) * I
private def q (e k t : ℝ) : ℂ := xiReading (low e k t) / xiReading (high e k t)
private def p (e k t : ℝ) : ℂ := (1 - q e k t) / line t
private def r (e k t : ℝ) : ℂ := 1 / line t -
  riemannZeta (low e k t) / (low e k t * riemannZeta (high e k t))

private theorem z_im (e k t : ℝ) : (z e k t).im = k * e := by
  simp [z, Complex.mul_im]

private theorem point_re (x t : ℝ) : (point x t).re = x := by
  simp [point, Complex.mul_re]

private theorem q_conj (e k t : ℝ) : q e k t = conj (B e (z e k t)) := by
  rw [B_eq_scattering, z, identify_scattering]
  simp [q, low, high]

private theorem q_bound {e k : ℝ} (he : 0 < e) (hk : 0 ≤ k) (t : ℝ) : ‖q e k t‖ ≤ 1 := by
  rw [q_conj, Complex.norm_conj]
  exact B_bound _ he _ (by rw [z_im]; positivity)

private theorem q_continuous {e k : ℝ} (he : 0 < e) (hk : 0 ≤ k) :
    Continuous (q e k) := by
  have hz : Continuous (z e k) := by unfold z; fun_prop
  rw [show q e k = (fun t => conj (B e (z e k t))) from funext (q_conj e k)]
  apply Complex.continuous_conj.comp
  exact (B_diff e).continuousOn.comp_continuous hz (fun t => by
    change -e < (z e k t).im
    rw [z_im]
    linarith [mul_nonneg hk he.le])

private theorem arithmetic_sub_completed {e k : ℝ}
    (he : 0 < e) (he₁ : e ≤ 1 / 8) (hk : 0 ≤ k) (hk₁ : k ≤ 1) (t : ℝ) :
    r e k t - p e k t = -q e k t * correction e k t := by
  have hl : 0 < (low e k t).re := by
    rw [low, point_re]
    nlinarith [mul_nonneg hk he.le]
  have hl₁ : (low e k t).re < 1 := by
    rw [low, point_re]
    linarith [mul_nonneg (sub_nonneg.mpr hk₁) he.le]
  have hh : 1 / 2 < (high e k t).re := by
    rw [high, point_re]
    linarith [mul_pos (show 0 < 1 + k by linarith) he]
  have hh₁ : (high e k t).re < 1 := by
    rw [high, point_re]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk₁) he.le]
  have hPole {s : ℂ} (hs : s.re < 1) : s ≠ 1 := by intro h; simp [h] at hs
  have hZero {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by intro h; simp [h] at hs
  have hA {s : ℂ} (hs : 0 < s.re) (hs₁ : s.re < 1) : completion s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hZero hs) (sub_ne_zero.mpr (hPole hs₁)))
      (Gammaℝ_ne_zero_of_re_pos hs)) (by norm_num)
  have hζ : riemannZeta (high e k t) ≠ 0 := by
    intro h
    apply (ne_of_gt hh)
    exact riemannHypothesis _ h (by
      rintro ⟨n, hn⟩
      rw [hn] at hh
      simp at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]) (hPole hh₁)
  have h₀ : line t ≠ 0 := by
    apply hZero
    norm_num [line, Complex.mul_re]
  unfold r p q
  rw [xi_mul_zeta hl (hPole hl₁), xi_mul_zeta (by linarith) (hPole hh₁)]
  have hHigh : 0 < (high e k t).re := by linarith
  exact scalar_error _ _ (riemannZeta (low e k t)) _ _ _
    (hA hl hl₁) (hA hHigh hh₁) hζ h₀ (hZero hl)

private theorem toLp_energy {μ : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  rw [squared_norm_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun t h => by simpa only using congrArg (fun c : ℂ => ‖c‖ ^ 2) h)

private theorem poisson_amplitude {e k : ℝ} (he : 0 < e) (hk : 0 ≤ k) :
    MemLp (p e k) 2 mellinMeasure := by
  let f := fun t => 1 - q e k t
  have hCont : Continuous f := continuous_const.sub (q_continuous he hk)
  have hMem : MemLp f 2 (cauchyMeasure 0 (1 / 2 : ℝ≥0)) := by
    refine MemLp.of_bound hCont.aestronglyMeasurable 2 ?_
    filter_upwards with t
    change ‖(1 : ℂ) - q e k t‖ ≤ 2
    have h := (norm_sub_le (1 : ℂ) (q e k t)).trans (add_le_add_right (q_bound he hk t) ‖(1 : ℂ)‖)
    norm_num at h
    exact h
  exact change_memLp f hCont hMem

private theorem completed_energy (e k : ℝ) :
    (∫ t : ℝ, ‖p e k t‖ ^ 2 ∂mellinMeasure) =
      ∫ t : ℝ, ‖1 - shiftedXiScattering (e : ℂ) (z e k t)‖ ^ 2
        ∂cauchyMeasure 0 (1 / 2 : ℝ≥0) := by
  unfold p mellinMeasure
  rw [← change_energy (fun t => 1 - q e k t)]
  apply integral_congr_ae
  filter_upwards with t
  rw [q_conj, B_eq_scattering, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, map_one]

private theorem norm_comparison : ∃ K : ℝ, 0 < K ∧ ∀ e k : ℝ,
    0 < e → e ≤ 1 / 8 → 0 ≤ k → k ≤ 1 →
    |Real.sqrt (∫ t, ‖r e k t‖ ^ 2 ∂mellinMeasure) -
      Real.sqrt (∫ t, ‖1 - shiftedXiScattering (e : ℂ) (z e k t)‖ ^ 2
        ∂cauchyMeasure 0 (1 / 2 : ℝ≥0))| ≤ K * e := by
  obtain ⟨K, hK, hCorr⟩ := uniform_completion_factor_mellin_error
  refine ⟨K, hK, ?_⟩
  intro e k he he₁ hk hk₁
  obtain ⟨hC, hCnorm⟩ := hCorr e k he.le he₁ hk hk₁
  have hp := poisson_amplitude he hk
  have hdEq : r e k - p e k = fun t => -q e k t * correction e k t :=
    funext (arithmetic_sub_completed he he₁ hk hk₁)
  have hdBound : ∀ᵐ t ∂mellinMeasure, ‖(r e k - p e k) t‖ ≤ ‖correction e k t‖ := by
    rw [hdEq]
    filter_upwards with t
    rw [norm_mul, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (q_bound he hk t)
  have hdMeas : AEStronglyMeasurable (r e k - p e k) mellinMeasure := by
    rw [hdEq]
    exact ((q_continuous he hk).aestronglyMeasurable.neg.mul hC.aestronglyMeasurable)
  have hd : MemLp (r e k - p e k) 2 mellinMeasure := hC.of_le hdMeas hdBound
  have hr : MemLp (r e k) 2 mellinMeasure := by
    simpa only [sub_add_cancel] using hd.add hp
  rw [← completed_energy, ← toLp_energy hr, ← toLp_energy hp,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [← toLp_energy hC, Real.sqrt_sq (norm_nonneg _)] at hCnorm
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← MemLp.toLp_sub]
  refine le_trans ?_ hCnorm
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hC.eLpNorm_ne_top (eLpNorm_mono_ae hdMeas hdBound)

private theorem energy_uniform_bound (a : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ratio ∈ Icc (0 : ℝ) 1,
      (∫ t : ℝ, ‖1 - shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
        ((t : ℂ) + ((ratio * h : ℝ) : ℂ) * I)‖ ^ 2 ∂cauchyMeasure 0 a) ≤ C * h := by
  let mass := ∑' n : ℕ, (actualData.multiplicity n : ℝ) *
    cauchyPDFReal 0 a (actualData.gamma n).re
  have hMass : 0 ≤ mass := by
    apply tsum_nonneg
    intro n
    unfold cauchyPDFReal
    positivity
  refine ⟨4 * Real.pi * mass + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (shifted_xi_height_energy_first_order a)
    (1 : ℝ) zero_lt_one, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hlim hh
  intro ratio hr
  change 0 < h at hh
  let depth := 4 * ratio * (1 - ratio)
  have hDepth₀ : 0 ≤ depth := mul_nonneg (mul_nonneg (by norm_num) hr.1) (sub_nonneg.mpr hr.2)
  have hDepth₁ : depth ≤ 1 := by dsimp [depth]; nlinarith only [sq_nonneg (2 * ratio - 1)]
  have hDeficit : 0 ≤ ∑' n : ℕ, cauchyPDFReal 0 a (actualData.gamma n).re *
      ∫ u : ℝ, deficit (actualData.multiplicity n) depth u := by
    refine tsum_nonneg fun n => mul_nonneg ?_ ?_
    · unfold cauchyPDFReal
      positivity
    · apply integral_nonneg
      intro u
      have hden : 0 < 1 + u ^ 2 := by positivity
      have hquot₀ := div_nonneg hDepth₀ hden.le
      have hquot₁ := (div_le_one hden).2 (hDepth₁.trans (by linarith [sq_nonneg u]))
      exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hquot₁) (by linarith))
  have hAnchor : 4 * Real.pi * (1 - ratio) * mass ≤ 4 * Real.pi * mass := by
    calc
      _ ≤ (4 * Real.pi * 1) * mass := by gcongr; linarith [hr.1]
      _ = _ := by ring
  have hb := hlim ratio hr
  rw [dist_comm, Real.dist_eq, abs_lt] at hb
  have hbUpper := hb.2
  change h⁻¹ * (∫ t : ℝ, ‖1 - shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
      ((t : ℂ) + ((ratio * h : ℝ) : ℂ) * I)‖ ^ 2 ∂cauchyMeasure 0 a) -
    (4 * Real.pi * (1 - ratio) * mass -
      ∑' n : ℕ, cauchyPDFReal 0 a (actualData.gamma n).re *
        ∫ u : ℝ, deficit (actualData.multiplicity n) depth u) < 1 at hbUpper
  rw [← div_le_iff₀ hh, div_eq_inv_mul]
  linarith only [hbUpper, hDeficit, hAnchor]

private theorem rescale_uniform {F : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hF : TendstoUniformlyOn F L (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun e k => (1 + k) * F ((1 + k) * e) (k / (1 + k)))
      (fun k => (1 + k) * L (k / (1 + k))) (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun tol htol => ?_
  have h := Metric.tendstoUniformlyOn_iff.mp hF (tol / 2) (by positivity)
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d / 2 by positivity)] with e he
  intro k hk
  have h1k : 0 < 1 + k := by linarith [hk.1]
  have hr : k / (1 + k) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hk.1 h1k.le, (div_le_one h1k).mpr (by linarith)⟩
  have hh : 0 < (1 + k) * e := mul_pos h1k he.1
  have hh' : (1 + k) * e < d := by
    calc
      _ ≤ 2 * e := mul_le_mul_of_nonneg_right (by linarith [hk.2]) he.1.le
      _ < d := by linarith [he.2]
  have hz := hball ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos h1k, abs_of_pos he.1] using hh', hh⟩
    (k / (1 + k)) hr
  rw [Real.dist_eq] at hz ⊢
  rw [← mul_sub, abs_mul, abs_of_pos h1k]
  exact ((mul_le_mul_of_nonneg_right (show 1 + k ≤ 2 by linarith [hk.2]) (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hz (by norm_num))).trans_eq (by ring)


def poissonEnergy (e k : ℝ) : ℝ :=
  ∫ t, ‖1 - shiftedXiScattering (e : ℂ) (z e k t)‖ ^ 2 ∂cauchyMeasure 0 (1 / 2 : ℝ≥0)

private def A (e k : ℝ) : ℝ := ∫ t, ‖r e k t‖ ^ 2 ∂mellinMeasure

private theorem depth_ratio {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    k / (1 + k) ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < 1 + k := by linarith [hk.1]
  exact ⟨div_nonneg hk.1 h.le, (div_le_one h).mpr (by linarith)⟩

private theorem ratio_scales {k : ℝ} (hk : 0 ≤ k) (e : ℝ) :
    (1 - k / (1 + k)) * ((1 + k) * e) = e ∧
      k / (1 + k) * ((1 + k) * e) = k * e := by
  have h : 1 + k ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · field_simp

private theorem weighted_energy_bound : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k ∈ Icc (0 : ℝ) 1, poissonEnergy e k ≤ C * e := by
  obtain ⟨C, hC, hEventually⟩ := energy_uniform_bound (1 / 2 : ℝ≥0)
  obtain ⟨d, hd, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hEventually
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d / 2 by positivity)] with e he
  intro k hk
  have hk' : 0 < 1 + k := by linarith [hk.1]
  have hh : 0 < (1 + k) * e := mul_pos hk' he.1
  have hBound : (1 + k) * e ≤ 2 * e :=
    mul_le_mul_of_nonneg_right (by linarith [hk.2]) he.1.le
  have hh' : (1 + k) * e < d := hBound.trans_lt (by linarith [he.2])
  have hmem : (1 + k) * e ∈ Metric.ball 0 d := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hk', abs_of_pos he.1] using hh'
  have hb := hBall ⟨hmem, hh⟩ (k / (1 + k)) (depth_ratio hk)
  obtain ⟨heq, hkEq⟩ := ratio_scales hk.1 e
  rw [heq, hkEq] at hb
  change poissonEnergy e k ≤ C * ((1 + k) * e) at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hBound hC.le).trans_eq (by ring))

private theorem nonneg_A (e k : ℝ) : 0 ≤ A e k := integral_nonneg fun _ => sq_nonneg _
private theorem nonneg_P (e k : ℝ) : 0 ≤ poissonEnergy e k := integral_nonneg fun _ => sq_nonneg _

private theorem squared_comparison : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k ∈ Icc (0 : ℝ) 1,
      |A e k / e - poissonEnergy e k / e| ≤ K * (2 * Real.sqrt C * Real.sqrt e + K * e) := by
  obtain ⟨K, hK, hNorm⟩ := norm_comparison
  obtain ⟨C, hC, hP⟩ := weighted_energy_bound
  refine ⟨K, C, hK, hC, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8), hP] with e he hep
  intro k hk
  have hepos : 0 < e := he.1
  have h := hNorm e k hepos he.2.le hk.1 hk.2
  change |Real.sqrt (A e k) - Real.sqrt (poissonEnergy e k)| ≤ K * e at h
  have hSqrtP : Real.sqrt (poissonEnergy e k) ≤ Real.sqrt C * Real.sqrt e := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.sqrt_le_sqrt (hep k hk)
  have hSum : Real.sqrt (A e k) + Real.sqrt (poissonEnergy e k) ≤
      2 * Real.sqrt C * Real.sqrt e + K * e := by
    have hup := (le_abs_self _).trans h
    linarith
  calc
    _ = |A e k - poissonEnergy e k| / e := by rw [← sub_div, abs_div, abs_of_pos hepos]
    _ = (|Real.sqrt (A e k) - Real.sqrt (poissonEnergy e k)| *
          (Real.sqrt (A e k) + Real.sqrt (poissonEnergy e k))) / e := by
      congr 1
      have heq : A e k - poissonEnergy e k =
          (Real.sqrt (A e k) - Real.sqrt (poissonEnergy e k)) *
            (Real.sqrt (A e k) + Real.sqrt (poissonEnergy e k)) := by
        nlinarith only [Real.sq_sqrt (nonneg_A e k), Real.sq_sqrt (nonneg_P e k)]
      rw [heq, abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt (A e k) + Real.sqrt (poissonEnergy e k) by positivity)]
    _ ≤ ((K * e) * (2 * Real.sqrt C * Real.sqrt e + K * e)) / e :=
      div_le_div_of_nonneg_right (mul_le_mul h hSum (by positivity) (by positivity)) hepos.le
    _ = _ := by field_simp

def poissonCoefficient (ratio : ℝ) : ℝ :=
  4 * Real.pi * (1 - ratio) *
    (∑' n : ℕ, (actualData.multiplicity n : ℝ) *
      cauchyPDFReal 0 (1 / 2 : ℝ≥0) (actualData.gamma n).re) -
    ∑' n : ℕ, cauchyPDFReal 0 (1 / 2 : ℝ≥0) (actualData.gamma n).re *
      ∫ u : ℝ, deficit (actualData.multiplicity n) (4 * ratio * (1 - ratio)) u

private theorem weighted_poisson_limit :
    TendstoUniformlyOn (fun e k => poissonEnergy e k / e)
      (fun k => (1 + k) * poissonCoefficient (k / (1 + k)))
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  have hp := rescale_uniform (shifted_xi_height_energy_first_order (1 / 2 : ℝ≥0))
  apply hp.congr
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
  intro k hk
  change 0 < e at he
  obtain ⟨heq, hkEq⟩ := ratio_scales hk.1 e
  dsimp only
  rw [heq, hkEq]
  change (1 + k) * (((1 + k) * e)⁻¹ * poissonEnergy e k) = poissonEnergy e k / e
  have hne : 1 + k ≠ 0 := by linarith [hk.1]
  field_simp

private theorem weighted_arithmetic_symbol_limit :
    TendstoUniformlyOn (fun e k => A e k / e)
      (fun k => (1 + k) * poissonCoefficient (k / (1 + k)))
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  obtain ⟨K, C, _, _, hCompare⟩ := squared_comparison
  have hRadius : Tendsto (fun e : ℝ => K * (2 * Real.sqrt C * Real.sqrt e + K * e))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hCont : Continuous (fun e : ℝ => K * (2 * Real.sqrt C * Real.sqrt e + K * e)) := by
      fun_prop
    simpa using (hCont.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp weighted_poisson_limit (η / 2) (by positivity),
    hCompare, hRadius.eventually_lt_const (show 0 < η / 2 by positivity)] with e hP hA hSmall
  intro k hk
  have h₁ := hP k hk
  have h₂ := (hA k hk).trans_lt hSmall
  change dist ((1 + k) * poissonCoefficient (k / (1 + k))) (poissonEnergy e k / e) < η / 2 at h₁
  have h₂' : dist (poissonEnergy e k / e) (A e k / e) < η / 2 := by
    rwa [dist_comm, Real.dist_eq]
  have hTri' := dist_triangle ((1 + k) * poissonCoefficient (k / (1 + k))) (poissonEnergy e k / e) (A e k / e)
  linarith


open D5.S3.Weil.Analytic.NymanMellinArithmetic
open D5.S3.Weil.Analytic.NymanRieszHalflineRate
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (target target_coe_ae)
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct

def halflineEnergy (e k : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ‖continuousSynthesis e k x + (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x‖ ^ 2

private theorem halfline_eq_symbol {e k : ℝ} (he : 0 < e) (he₁ : e ≤ 1 / 8)
    (hk : 0 ≤ k) (hk₁ : k ≤ 1) : halflineEnergy e k = A e k := by
  obtain ⟨hm, hnorm⟩ := arithmetic_residual_norm_sq he (by linarith) hk hk₁
  let g := hm.toLp (continuousSynthesis e k)
  have hindicator : Ioo (0 : ℝ) 1 =ᵐ[positiveMeasure] Ioc (0 : ℝ) 1 := by
    exact ae_restrict_of_ae (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))
  have hnormPhysical : halflineEnergy e k = ‖g + target‖ ^ 2 := by
    rw [squared_norm_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add g target, MemLp.coeFn_toLp hm,
      target_coe_ae, hindicator] with x hadd hg ht hi
    rw [hadd, Pi.add_apply, show g x = continuousSynthesis e k x from hg, ht]
    simp only [indicator_apply, hi]
  refine hnormPhysical.trans (hnorm.trans ?_)
  unfold A
  apply integral_congr_ae
  filter_upwards with t
  rw [r]
  have h₀ : ((((1 / 2 + (0 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * I) = line t := by simp [line]
  have hl : ((((1 / 2 + (k - 1) * e) : ℝ) : ℂ) + (t : ℂ) * I) = low e k t := by
    rw [low, point]
    congr 2
    ring
  have hh : ((((1 / 2 + (k + 1) * e) : ℝ) : ℂ) + (t : ℂ) * I) = high e k t := by
    rw [high, point]
    congr 2
    ring
  change ‖1 / ((((1 / 2 + (0 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * I) +
    -riemannZeta ((((1 / 2 + (k - 1) * e) : ℝ) : ℂ) + (t : ℂ) * I) /
      ((((1 / 2 + (k - 1) * e) : ℝ) : ℂ) + (t : ℂ) * I) *
      (riemannZeta ((((1 / 2 + (k + 1) * e) : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ ^ 2 = _
  rw [h₀, hl, hh]
  congr 2
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem weighted_nyman_halfline_first_order :
    TendstoUniformlyOn (fun e k => halflineEnergy e k / e)
      (fun k => (1 + k) * poissonCoefficient (k / (1 + k)))
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  refine weighted_arithmetic_symbol_limit.congr ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with e he
  intro k hk
  dsimp only
  rw [halfline_eq_symbol he.1 he.2.le hk.1 hk.2]


private theorem normalized_quotient_norm_tendsto_zero {f : ℂ → ℂ} {s d : ℂ}
    (hd : HasDerivAt f d s) (hn : f s ≠ 0) :
    TendstoUniformlyOn
      (fun e k : ℝ => ‖1 - f (s + (((k - 1) * e : ℝ) : ℂ)) /
        f (s + (((k + 1) * e : ℝ) : ℂ))‖ / Real.sqrt e)
      (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) := by
  obtain ⟨C, hC⟩ := hd.isBigO_sub.bound
  have hNpos : 0 < ‖f s‖ := norm_pos_iff.mpr hn
  have hL : ∀ᶠ z in 𝓝 s, ‖f s‖ / 2 < ‖f z‖ :=
    (hd.continuousAt.norm.tendsto).eventually_const_lt (by linarith)
  obtain ⟨δ, hδ, hδuse⟩ := Metric.eventually_nhds_iff.mp (hC.and hL)
  let M : ℝ := (4 * |C|) / (‖f s‖ / 2)
  have hrad : Tendsto (fun e : ℝ => M * Real.sqrt e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ => M * Real.sqrt e) := continuous_const.mul Real.continuous_sqrt
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro tol htol
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < δ / 2),
    hrad.eventually_lt_const htol] with e he hradlt
  intro k hk
  let low : ℂ := s + (((k - 1) * e : ℝ) : ℂ)
  let high : ℂ := s + (((k + 1) * e : ℝ) : ℂ)
  have hb (a : ℝ) (ha : |a| ≤ 2) : ‖s + (((a * e : ℝ)) : ℂ) - s‖ ≤ 2 * e := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos he.1]
    exact mul_le_mul_of_nonneg_right ha he.1.le
  have hbLow : ‖low - s‖ ≤ 2 * e := hb _ (abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩)
  have hbHigh : ‖high - s‖ ≤ 2 * e := hb _ (abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩)
  have hLow := hδuse (y := low) (by rw [dist_eq_norm]; linarith [he.2])
  have hHigh := hδuse (y := high) (by rw [dist_eq_norm]; linarith [he.2])
  have hh : 0 < ‖f high‖ := by linarith [hHigh.2]
  have hdiff : ‖f high - f low‖ ≤ 4 * |C| * e := by
    have hbound {z : ℂ} (hz : ‖z - s‖ ≤ 2 * e) (h : ‖f z - f s‖ ≤ C * ‖z - s‖) :
        ‖f z - f s‖ ≤ |C| * (2 * e) :=
      h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hz (abs_nonneg C)))
    calc
      _ ≤ ‖f high - f s‖ + ‖f s - f low‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [norm_sub_rev (f s) (f low)]
        linarith [hbound hbHigh hHigh.1, hbound hbLow hLow.1]
  have hquot : ‖1 - f low / f high‖ ≤ M * e := by
    rw [← div_self (norm_pos_iff.mp hh), ← sub_div, norm_div]
    calc
      _ ≤ (4 * |C| * e) / ‖f high‖ := div_le_div_of_nonneg_right hdiff hh.le
      _ ≤ (4 * |C| * e) / (‖f s‖ / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) he.1.le) (half_pos hNpos) hHigh.2.le
      _ = M * e := by dsimp [M]; ring
  have hs : 0 < Real.sqrt e := Real.sqrt_pos.2 he.1
  have hnormalized : ‖1 - f low / f high‖ / Real.sqrt e ≤ M * Real.sqrt e := by
    apply (div_le_iff₀ hs).mpr
    rw [mul_assoc, ← pow_two, Real.sq_sqrt he.1.le]
    exact hquot
  rw [Real.dist_eq]
  change |0 - ‖1 - f low / f high‖ / Real.sqrt e| < tol
  rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  exact hnormalized.trans_lt hradlt

open D5.S3.Analytic.ShiftedXiPoisson.ShiftedPoissonSemigroup
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData

private theorem ae_nonzero_xi_on_line : ∀ᵐ t ∂mellinMeasure, xiReading (line t) ≠ 0 := by
  apply Measure.ae_smul_measure
  filter_upwards [(Set.countable_range (fun n : ℕ => (zetaZeroData.zero n).im)).ae_notMem
    (volume : Measure ℝ)] with t ht hZero
  obtain ⟨n, hn, _⟩ := zetaZeroData_exhaustiveUnique ((xiReading_eq_zero_iff_nontrivial _).mp hZero)
  apply ht
  exact ⟨n, by simpa [line, Complex.mul_im] using congrArg Complex.im hn⟩

private theorem normalized_poisson_pointwise_zero :
    ∀ᵐ t ∂mellinMeasure,
      TendstoUniformlyOn (fun e k => ‖p e k t‖ / Real.sqrt e)
        (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) := by
  filter_upwards [ae_nonzero_xi_on_line] with t ht
  have h := normalized_quotient_norm_tendsto_zero
    (xi_reading_differentiable (line t)).hasDerivAt ht
  have hc : UniformContinuous (fun x : ℝ => ‖line t‖⁻¹ * x) :=
    uniformContinuous_const_smul (‖line t‖⁻¹)
  have hm := hc.comp_tendstoUniformlyOn h
  convert hm using 1
  · funext e k
    have hl : low e k t = line t + (((k - 1) * e : ℝ) : ℂ) := by
      simp [low, point, line]
      ring
    have hh : high e k t = line t + (((k + 1) * e : ℝ) : ℂ) := by
      simp [high, point, line]
      ring
    rw [p, norm_div, q, hl, hh]
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  · funext k
    simp

section WeightedDominatedLimit

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
  {l : Filter ι} [l.IsCountablyGenerated]

private theorem integral_weighted_tendsto_zero
    {u : ι → α → ℝ} {w : α → ℝ} {M : ℝ}
    (hw : MemLp w 2 μ) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hu : ∀ᶠ i in l, MemLp (u i) 2 μ)
    (hun : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ u i x)
    (hM : ∀ᶠ i in l, (∫ x, u i x ^ 2 ∂μ) ≤ M)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (u · x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, u i x * w x ∂μ) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hun] with i hi
    exact ha.trans_le (integral_nonneg_of_ae (hi.mp (hwn.mono fun x hwx hux => mul_nonneg hux hwx)))
  · let A : ℝ := 2 * (|M| + 1) / b
    have hA : 0 < A := by dsimp [A]; positivity
    have hHalf : M / A < b / 2 := by
      apply (div_lt_iff₀ hA).2
      have hId : b / 2 * A = |M| + 1 := by
        dsimp [A]
        field_simp
      rw [hId]
      linarith [le_abs_self M]
    let F : ι → α → ℝ := fun i x => min (u i x * w x) (A * w x ^ 2)
    have hMajor : Integrable (fun x => A * w x ^ 2) μ := hw.integrable_sq.const_mul A
    have hFinMeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ := by
      filter_upwards [hu] with i hi
      exact (hi.aestronglyMeasurable.mul hw.aestronglyMeasurable).aemeasurable.min
        hMajor.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
    have hFinDom : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ A * w x ^ 2 := by
      filter_upwards [hun] with i hi
      filter_upwards [hi, hwn] with x hux hwx
      have hnonneg : 0 ≤ F i x := le_min (mul_nonneg hux hwx) (by positivity)
      rw [Real.norm_of_nonneg hnonneg]
      exact min_le_right _ _
    have hFLimit : ∀ᵐ x ∂μ, Tendsto (F · x) l (𝓝 ((0 : α → ℝ) x)) := by
      filter_upwards [hpoint] with x hx
      have hc : 0 ≤ A * w x ^ 2 := by positivity
      have hFn := (hx.mul_const (w x)).min (tendsto_const_nhds (x := A * w x ^ 2))
      rw [zero_mul, min_eq_left hc] at hFn
      exact hFn
    have hDct := tendsto_integral_filter_of_dominated_convergence _ hFinMeas hFinDom hMajor hFLimit
    have hSmall : ∀ᶠ i in l, (∫ x, F i x ∂μ) < b / 2 := by
      have h0 : Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 0) := by simpa using hDct
      exact (tendsto_order.1 h0).2 _ (by positivity)
    filter_upwards [hu, hun, hM, hSmall, hFinMeas, hFinDom] with i hi hin hib hs hm hd
    have hProd : Integrable (fun x => u i x * w x) μ := hi.integrable_mul hw
    have hFin : Integrable (F i) μ := hMajor.mono' hm hd
    have hTail : Integrable (fun x => u i x ^ 2 / A) μ := hi.integrable_sq.div_const A
    have hCompare : ∀ᵐ x ∂μ, u i x * w x ≤ F i x + u i x ^ 2 / A := by
      filter_upwards [hin, hwn] with x hux hwx
      by_cases h : u i x * w x ≤ A * w x ^ 2
      · dsimp [F]
        rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · have hcut : A * w x < u i x := by
          by_contra! hcut
          apply h
          calc
            u i x * w x ≤ (A * w x) * w x := mul_le_mul_of_nonneg_right hcut hwx
            _ = A * w x ^ 2 := by ring
        have hbound : u i x * w x ≤ u i x ^ 2 / A := by
          apply (le_div_iff₀ hA).2
          calc
            u i x * w x * A = u i x * (A * w x) := by ring
            _ ≤ u i x * u i x := mul_le_mul_of_nonneg_left hcut.le hux
            _ = u i x ^ 2 := by ring
        have hFn : 0 ≤ F i x := le_min (mul_nonneg hux hwx) (by positivity)
        linarith
    calc
      _ ≤ ∫ x, F i x + u i x ^ 2 / A ∂μ := integral_mono_ae hProd (hFin.add hTail) hCompare
      _ = (∫ x, F i x ∂μ) + (∫ x, u i x ^ 2 ∂μ) / A := by rw [integral_add hFin hTail, integral_div]
      _ < b := by
        have hTailSmall := (div_le_div_of_nonneg_right hib hA.le).trans_lt hHalf
        linarith

end WeightedDominatedLimit

private theorem normalized_poisson_weighted_limit {w : ℝ → ℝ}
    (hw : MemLp w 2 mellinMeasure) (hwn : ∀ᵐ t ∂mellinMeasure, 0 ≤ w t) :
    TendstoUniformlyOn (fun e k => ∫ t, ‖p e k t‖ / Real.sqrt e * w t ∂mellinMeasure)
      (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) := by
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓟 (Icc (0 : ℝ) 1)
  let u (x : ℝ × ℝ) t := ‖p x.1 x.2 t‖ / Real.sqrt x.1
  have hu : ∀ᶠ x in l, MemLp (u x) 2 mellinMeasure := by
    refine eventually_prod_principal_iff.mpr ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
    intro k hk
    simpa [u, div_eq_mul_inv] using (poisson_amplitude he hk.1).norm.mul_const (Real.sqrt e)⁻¹
  have hun : ∀ᶠ x in l, ∀ᵐ t ∂mellinMeasure, 0 ≤ u x t :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => by dsimp [u]; positivity
  obtain ⟨C, _, hC⟩ := weighted_energy_bound
  have hBound : ∀ᶠ x in l, (∫ t, u x t ^ 2 ∂mellinMeasure) ≤ C := by
    refine eventually_prod_principal_iff.mpr ?_
    filter_upwards [hC, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e heC he
    intro k hk
    change 0 < e at he
    change (∫ t, (‖p e k t‖ / Real.sqrt e) ^ 2 ∂mellinMeasure) ≤ C
    simp_rw [div_pow, Real.sq_sqrt he.le]
    rw [integral_div, completed_energy]
    exact (div_le_iff₀ he).mpr (heC k hk)
  have hpoint : ∀ᵐ t ∂mellinMeasure, Tendsto (u · t) l (𝓝 0) := by
    filter_upwards [normalized_poisson_pointwise_zero] with t ht
    have hprod := tendstoUniformlyOn_iff_tendsto.mp ht
    have hdist := tendsto_uniformity_iff_dist_tendsto_zero.mp hprod
    have hn : Tendsto (fun x => ‖u x t‖) l (𝓝 0) := by
      simpa only [dist_comm (0 : ℝ), dist_zero_right] using hdist
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have h := integral_weighted_tendsto_zero hw hwn hu hun hBound hpoint
  apply tendstoUniformlyOn_iff_tendsto.mpr
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [dist_comm (0 : ℝ), dist_zero_right, norm_zero] using h.norm

private theorem energy_gap_scaled_bound {w : ℝ → ℝ}
    (hw : MemLp w 2 mellinMeasure) (hwn : ∀ t, 0 ≤ w t)
    {e k : ℝ} (he : 0 < e) (he₁ : e ≤ 1 / 8) (hk : k ∈ Icc (0 : ℝ) 1)
    (hwc : ∀ t, ‖correction e k t‖ ≤ e * w t) :
    |A e k - poissonEnergy e k| / (e * Real.sqrt e) ≤
      2 * (∫ t, ‖p e k t‖ / Real.sqrt e * w t ∂mellinMeasure) +
      Real.sqrt e * (∫ t, w t ^ 2 ∂mellinMeasure) := by
  have hSqrt : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  let u (t : ℝ) := ‖p e k t‖ / Real.sqrt e
  obtain ⟨K, _, hK⟩ := uniform_completion_factor_mellin_error
  obtain ⟨hCorr, _⟩ := hK e k he.le he₁ hk.1 hk.2
  have hp := poisson_amplitude he hk.1
  have hu : MemLp u 2 mellinMeasure := by
    simpa only [u, div_eq_mul_inv] using hp.norm.mul_const (Real.sqrt e)⁻¹
  have hDeltaEq : r e k - p e k = fun t => -q e k t * correction e k t :=
    funext (arithmetic_sub_completed he he₁ hk.1 hk.2)
  have hDelta t : ‖r e k t - p e k t‖ ≤ ‖correction e k t‖ := by
    rw [arithmetic_sub_completed he he₁ hk.1 hk.2, norm_mul, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (q_bound he hk.1 t)
  have hDeltaMeas : AEStronglyMeasurable (r e k - p e k) mellinMeasure := by
    rw [hDeltaEq]
    exact ((q_continuous he hk.1).aestronglyMeasurable.neg.mul hCorr.aestronglyMeasurable)
  have hd : MemLp (r e k - p e k) 2 mellinMeasure := hCorr.of_le hDeltaMeas
    (Eventually.of_forall hDelta)
  have hr : MemLp (r e k) 2 mellinMeasure := by simpa only [sub_add_cancel] using hd.add hp
  have hintR := (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr
  have hintP := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hintUW : Integrable (fun t => u t * w t) mellinMeasure := hu.integrable_mul hw
  have hintW := hw.integrable_sq
  have hnorm t : |‖r e k t‖ ^ 2 - ‖p e k t‖ ^ 2| / (e * Real.sqrt e) ≤
      2 * (u t * w t) + Real.sqrt e * w t ^ 2 := by
    have hD := (hDelta t).trans (hwc t)
    have hpp : 0 ≤ ‖p e k t‖ := norm_nonneg _
    apply (div_le_iff₀ (mul_pos he hSqrt)).2
    calc
      _ ≤ ‖r e k t - p e k t‖ * (2 * ‖p e k t‖ + ‖r e k t - p e k t‖) := energy_sub_le _ _
      _ ≤ (e * w t) * (2 * ‖p e k t‖ + e * w t) :=
        mul_le_mul hD (by linarith) (by positivity) (mul_nonneg he.le (hwn t))
      _ = _ := by
        dsimp [u]
        field_simp
        rw [Real.sq_sqrt he.le]
        ring
  have hintAbs := (hintR.sub hintP).abs.div_const (e * Real.sqrt e)
  have hintUpper := (hintUW.const_mul 2).add (hintW.const_mul (Real.sqrt e))
  rw [A, poissonEnergy, ← completed_energy, ← integral_sub hintR hintP]
  calc
    _ ≤ (∫ t, |‖r e k t‖ ^ 2 - ‖p e k t‖ ^ 2| ∂mellinMeasure) / (e * Real.sqrt e) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact abs_integral_le_integral_abs
    _ = ∫ t, |‖r e k t‖ ^ 2 - ‖p e k t‖ ^ 2| / (e * Real.sqrt e) ∂mellinMeasure := by
      rw [integral_div]
    _ ≤ ∫ t, (2 * (u t * w t) + Real.sqrt e * w t ^ 2) ∂mellinMeasure :=
      integral_mono hintAbs hintUpper hnorm
    _ = _ := by rw [integral_add (hintUW.const_mul 2) (hintW.const_mul _), integral_const_mul, integral_const_mul]

private theorem energy_gap_sharp_remainder {w : ℝ → ℝ}
    (hw : MemLp w 2 mellinMeasure) (hwn : ∀ t, 0 ≤ w t)
    (hwc : ∀ e k : ℝ, 0 < e → e ≤ 1 / 8 → k ∈ Icc (0 : ℝ) 1 →
      ∀ t, ‖correction e k t‖ ≤ e * w t) :
    TendstoUniformlyOn (fun e k => (A e k - poissonEnergy e k) / (e * Real.sqrt e))
      (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) := by
  have hw₀ := Eventually.of_forall (f := ae mellinMeasure) hwn
  have hCross := Metric.tendstoUniformlyOn_iff.mp (normalized_poisson_weighted_limit hw hw₀)
  have hCont : Continuous (fun e : ℝ => Real.sqrt e * (∫ t, w t ^ 2 ∂mellinMeasure)) :=
    Real.continuous_sqrt.mul continuous_const
  have hLim : Tendsto (fun e : ℝ => Real.sqrt e * (∫ t, w t ^ 2 ∂mellinMeasure))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hCont.continuousAt (x := 0)).continuousWithinAt.tendsto
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hCross (δ / 4) (by positivity), hLim.eventually_lt_const (show 0 < δ / 2 by positivity),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with e hCe hLe he
  intro k hk
  have hCrossBound := (le_abs_self _).trans_lt (by
    simpa [Real.dist_eq, zero_sub, abs_neg] using hCe k hk :
    |∫ t, ‖p e k t‖ / Real.sqrt e * w t ∂mellinMeasure| < δ / 4)
  have hh := energy_gap_scaled_bound hw hwn he.1 he.2.le hk (hwc e k he.1 he.2.le hk)
  rw [Real.dist_eq]
  simp only [zero_sub, abs_neg, abs_div,
    abs_of_pos (mul_pos he.1 (Real.sqrt_pos.mpr he.1))]
  linarith

private theorem arithmetic_energy_gap_uniform_little_o :
    TendstoUniformlyOn (fun e k => (A e k - poissonEnergy e k) / (e * Real.sqrt e))
      (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) := by
  let C : ℝ := 5 * (96 * Real.exp 5 + 4)
  let w (t : ℝ) := C * (2 + |t|) ^ (-3 / 4 : ℝ)
  have hwn (t : ℝ) : 0 ≤ w t := by dsimp [w, C]; positivity
  have hWcont : Continuous w := by
    apply continuous_const.mul
    apply (continuous_const.add continuous_abs).rpow_const
    intro t
    left
    change 2 + |t| ≠ (0 : ℝ)
    exact ne_of_gt (by linarith [abs_nonneg t])
  have hSquare (t : ℝ) : w t ^ 2 ≤ C ^ 2 * (1 + ‖t‖) ^ (-3 / 2 : ℝ) := by
    dsimp [w]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
    have hR : 0 < 2 + |t| := by linarith [abs_nonneg t]
    have hr : ((2 + |t|) ^ (-3 / 4 : ℝ)) ^ 2 = (2 + |t|) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      congr 1
      norm_num
    rw [hr]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hInt : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-3 / 2 : ℝ)) mellinMeasure := by
    have hv : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-3 / 2 : ℝ)) volume := by
      simpa only [show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by ring] using
        (integrable_one_add_norm (E := ℝ) (μ := volume) (r := (3 / 2 : ℝ)) (by norm_num))
    exact hv.smul_measure ENNReal.ofReal_ne_top
  have hw : MemLp w 2 mellinMeasure := by
    apply (memLp_two_iff_integrable_sq hWcont.aestronglyMeasurable).2
    refine (hInt.const_mul (C ^ 2)).mono' (hWcont.pow 2).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg (w t))]
    exact hSquare t
  refine energy_gap_sharp_remainder hw hwn ?_
  intro e k he heMax hk t
  calc
    _ ≤ C * e * (2 + |t|) ^ (-3 / 4 : ℝ) :=
      correction_majorant e k t he.le heMax hk.1 hk.2
    _ = e * w t := by dsimp [w]; ring


theorem halfline_poisson_gap_uniform_little_o :
    TendstoUniformlyOn (fun e k => (halflineEnergy e k - poissonEnergy e k) / (e * Real.sqrt e))
      (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) := by
  refine arithmetic_energy_gap_uniform_little_o.congr ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with e he
  intro k hk
  dsimp only
  rw [halfline_eq_symbol he.1 he.2.le hk.1 hk.2]

end

end D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer
