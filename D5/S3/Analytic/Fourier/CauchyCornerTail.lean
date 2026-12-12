/- GID: D5/S3/Analytic/Fourier/CauchyCornerTail
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace-norm bound for a Cauchy corner with an unbounded input tail. -/

import D5.S3.Analytic.Fourier.CauchyCornerTrace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Cauchy corners on measurable tails -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt
open scoped ENNReal ComplexConjugate
open D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem

namespace D5.S3.Analytic.Fourier.CauchyCornerTail

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "ρ" => ((Real.sqrt 2)⁻¹)

private def rotation : ℂ := ⟨ρ, ρ⟩

private theorem rotation_sq : ρ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem rotation_norm : ‖rotation‖ = 1 := by
  have hsq : ‖rotation‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change ρ * ρ + ρ * ρ = 1
    linarith only [rotation_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using hsq)

private def rate (a x : ℝ) : ℂ :=
  (a : ℂ) / 2 * rotation + conj rotation * (x : ℂ)

private theorem rate_re (a x : ℝ) : (rate a x).re = ρ * (a / 2 + x) := by
  simp [rate, rotation, Complex.mul_re]
  ring

private def denom (a u v : ℝ) : ℂ := (a : ℂ) - Complex.I * (↑u + ↑v)

/-- The Cauchy kernel on the output interval and the measurable input set, extended by zero. -/
def tailKernel (a m : ℝ) (J : Set ℝ) : ℝ × ℝ → ℂ :=
  (Ioo 0 m ×ˢ J).indicator fun p => (denom a p.1 p.2)⁻¹

private def feature (c : ℂ) (a shift exponent : ℝ) (S : Set ℝ) : ℝ × ℝ → ℂ :=
  (Ioi 0 ×ˢ S).indicator fun p =>
    c * Complex.exp (-rate a (p.2 + shift) * (p.1 : ℂ)) * (↑(p.1 ^ exponent) : ℂ)

private theorem feature_measurable (c : ℂ) (a shift exponent : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) : Measurable (feature c a shift exponent S) := by
  apply Measurable.indicator _ (measurableSet_Ioi.prod hS)
  unfold rate
  fun_prop

private theorem feature_sq (c : ℂ) (hc : ‖c‖ = 1) (a shift exponent : ℝ)
    (S : Set ℝ) (p : ℝ × ℝ) :
    ‖feature c a shift exponent S p‖ ^ 2 =
      (Ioi 0 ×ˢ S).indicator (fun p : ℝ × ℝ =>
        p.1 ^ (exponent + exponent) * Real.exp (-(ρ * (a + 2 * (p.2 + shift))) * p.1)) p := by
  by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ S
  · have ht : 0 < p.1 := hp.1
    simp only [feature, indicator_of_mem hp, norm_mul, hc, one_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
      mul_pow, ← Real.exp_nat_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.neg_re, rate_re]
    rw [pow_two, ← Real.rpow_add ht, mul_comm]
    norm_cast
    congr 1
    ring
  · simp [feature, indicator_of_notMem hp]

private def timeWeight (d w : ℝ) : ℝ := w ^ (-(1 / 2) : ℝ) * Real.exp (-d * w)

private theorem timeWeight_integrable {d : ℝ} (hd : 0 < d) :
    IntegrableOn (timeWeight d) (Ioi 0) := by
  change IntegrableOn (fun w : ℝ => w ^ (-(1 / 2) : ℝ) * Real.exp (-d * w)) (Ioi 0)
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2))
      (by norm_num) (by norm_num) hd

private theorem timeWeight_integral {d : ℝ} (hd : 0 < d) :
    ∫ w in Ioi 0, timeWeight d w = Real.sqrt Real.pi / Real.sqrt d := by
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hd
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
    Real.sqrt_one, mul_comm (1 / Real.sqrt d), mul_one_div] at hh
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at hh
  simpa only [timeWeight, neg_mul] using hh

private theorem tail_memLp {a m N : ℝ} {J : Set ℝ} (ha : 0 < a) (hN : 0 ≤ N)
    (hJ : MeasurableSet J) (hsub : J ⊆ Ioi N) :
    MemLp (tailKernel a m J) 2 volPair := by
  have hm : Measurable (tailKernel a m J) := by
    apply Measurable.indicator _ (measurableSet_Ioo.prod hJ)
    unfold denom
    fun_prop
  let f : ℝ → ℝ := (Ioo 0 m).indicator fun _ => 1
  let g : ℝ → ℝ := fun v => (a ^ 2 + v ^ 2)⁻¹
  have hf : Integrable f vol := (integrable_indicator_iff measurableSet_Ioo).2
    (integrableOn_const (by simp [Real.volume_Ioo]))
  have hg : Integrable g vol := by
    refine ((integrable_inv_one_add_mul_sq (inv_ne_zero ha.ne')).const_mul (a ^ 2)⁻¹).congr
      (.of_forall fun v => ?_)
    have h1 : 0 < 1 + (a⁻¹ * v) ^ 2 := by positivity
    have h2 : 0 < a ^ 2 + v ^ 2 := by positivity
    dsimp [g]
    field_simp
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine (hf.smul_prod hg).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun p => ?_)
  change ‖‖tailKernel a m J p‖ ^ 2‖ ≤ f p.1 * g p.2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ Ioo 0 m ×ˢ J
  · have hu : 0 < p.1 := hp.1.1
    have hv : 0 ≤ p.2 := hN.trans (hsub hp.2).le
    simp only [tailKernel, indicator_of_mem hp, norm_inv, inv_pow, Complex.sq_norm,
      Complex.normSq_apply, denom, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, one_mul, zero_sub, f, g, indicator_of_mem hp.1]
    apply inv_anti₀ (by positivity : 0 < a ^ 2 + p.2 ^ 2)
    nlinarith [mul_nonneg hu.le hv]
  · rw [tailKernel, indicator_of_notMem hp, norm_zero, zero_pow (by decide)]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) p.1) (by dsimp [g]; positivity)

private theorem output_energy {a m N : ℝ} (hd : 0 < ρ * (a + N)) (hm : 0 ≤ m) :
    let F := feature 1 a (N / 2) (-(1 / 4)) (Ioo 0 m)
    MemLp F 2 volPair ∧
      (∫ p, ‖F p‖ ^ 2 ∂volPair) ≤ m * (Real.sqrt Real.pi / Real.sqrt (ρ * (a + N))) := by
  dsimp only
  let f := (Ioi 0).indicator (timeWeight (ρ * (a + N)))
  let g : ℝ → ℝ := (Ioo 0 m).indicator fun _ => 1
  have hf : Integrable f vol :=
    (integrable_indicator_iff measurableSet_Ioi).2 (timeWeight_integrable hd)
  have hg : Integrable g vol := (integrable_indicator_iff measurableSet_Ioo).2
    (integrableOn_const (by simp [Real.volume_Ioo]))
  have hb : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) volPair := hf.smul_prod hg
  have hmeas := feature_measurable 1 a (N / 2) (-(1 / 4)) (S := Ioo 0 m) measurableSet_Ioo
  have hle (p : ℝ × ℝ) :
      ‖feature 1 a (N / 2) (-(1 / 4)) (Ioo 0 m) p‖ ^ 2 ≤ f p.1 * g p.2 := by
    rw [feature_sq 1 norm_one]
    by_cases hw : p.1 ∈ Ioi (0 : ℝ) <;> by_cases hx : p.2 ∈ Ioo (0 : ℝ) m
    · simp only [indicator_of_mem (show p ∈ Ioi 0 ×ˢ Ioo 0 m from ⟨hw, hx⟩),
        f, g, indicator_of_mem hw, indicator_of_mem hx, mul_one, timeWeight]
      rw [show -(1 / 4 : ℝ) + -(1 / 4) = -(1 / 2) by norm_num]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.rpow_nonneg (mem_Ioi.mp hw).le _)
      have hρ : 0 ≤ ρ := by positivity
      have hp : 0 ≤ p.1 := (mem_Ioi.mp hw).le
      have hrate : a + N ≤ a + 2 * (p.2 + N / 2) := by linarith [hx.1]
      simpa only [neg_mul] using
        neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hρ) hp)
    all_goals simp [f, g, hw, hx]
  have hi := hb.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hle p))
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hi, ?_⟩
  calc
    _ ≤ ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂volPair := integral_mono hi hb hle
    _ = _ := by
      rw [integral_prod_mul]
      change (∫ w, (Ioi 0).indicator (timeWeight (ρ * (a + N))) w) *
        (∫ x, (Ioo 0 m).indicator (fun _ => (1 : ℝ)) x) = _
      rw [integral_indicator measurableSet_Ioi, timeWeight_integral hd,
        integral_indicator measurableSet_Ioo]
      simp [hm, mul_comm]

private theorem spatial_exp {b N : ℝ} (hb : 0 < b) :
    IntegrableOn (fun v : ℝ => Real.exp (-b * (v - N))) (Ioi N) ∧
      (∫ v in Ioi N, Real.exp (-b * (v - N))) = b⁻¹ := by
  have he (v : ℝ) : Real.exp (-b * (v - N)) = Real.exp (b * N) * Real.exp (-b * v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) N).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hb), neg_div_neg_eq,
    ← mul_div_assoc, ← Real.exp_add]
  simp

private def inputDensity (a N : ℝ) : ℝ × ℝ → ℝ :=
  (Ioi 0 ×ˢ Ioi N).indicator fun p =>
    p.1 ^ (1 / 2 : ℝ) * Real.exp (-(ρ * (a + N)) * p.1) *
      Real.exp (-(2 * ρ * p.1) * (p.2 - N))

private theorem inputDensity_nonneg (a N : ℝ) (p : ℝ × ℝ) : 0 ≤ inputDensity a N p := by
  unfold inputDensity
  apply indicator_nonneg
  intro q hq
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (show 0 < q.1 from hq.1).le _)
    (Real.exp_pos _).le) (Real.exp_pos _).le

private theorem input_majorant {a N : ℝ} (hd : 0 < ρ * (a + N)) :
    Integrable (inputDensity a N) volPair ∧
      (∫ p, inputDensity a N p ∂volPair) =
        (Real.sqrt Real.pi / Real.sqrt (ρ * (a + N))) / (2 * ρ) := by
  let B := inputDensity a N
  have hB : Measurable B := by
    apply Measurable.indicator _ (measurableSet_Ioi.prod measurableSet_Ioi)
    fun_prop
  have hsection (w : ℝ) : Integrable (fun v : ℝ => B (w, v)) vol ∧
      (∫ v : ℝ, B (w, v)) = (Ioi 0).indicator (fun w =>
        timeWeight (ρ * (a + N)) w / (2 * ρ)) w := by
    by_cases hw : w ∈ Ioi (0 : ℝ)
    · have hw' : 0 < w := hw
      have hb : 0 < 2 * ρ * w := by positivity
      have he (v : ℝ) : B (w, v) = (Ioi N).indicator
          (fun v => w ^ (1 / 2 : ℝ) * Real.exp (-(ρ * (a + N)) * w) *
            Real.exp (-(2 * ρ * w) * (v - N))) v := by
        simp [B, inputDensity, indicator_apply, hw]
      simp_rw [he]
      rw [integral_indicator measurableSet_Ioi, indicator_of_mem hw]
      refine ⟨(integrable_indicator_iff measurableSet_Ioi).2
        ((spatial_exp (N := N) hb).1.const_mul _), ?_⟩
      rw [integral_const_mul, (spatial_exp (N := N) hb).2, timeWeight,
        Real.rpow_neg hw'.le, mul_inv]
      have hp : w ^ (1 / 2 : ℝ) * w⁻¹ = (w ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hw', ← Real.rpow_neg hw'.le]
        norm_num
      calc
        _ = (w ^ (1 / 2 : ℝ) * w⁻¹) * Real.exp (-(ρ * (a + N)) * w) * (2 * ρ)⁻¹ := by ring
        _ = _ := by rw [hp]; simp only [div_eq_mul_inv, one_mul]
    · simp [B, inputDensity, hw]
  have hi : Integrable B volPair := by
    refine (integrable_prod_iff hB.aestronglyMeasurable).2
      ⟨.of_forall fun w => (hsection w).1, ?_⟩
    have hnorm (w v : ℝ) : ‖B (w, v)‖ = B (w, v) :=
      Real.norm_of_nonneg (inputDensity_nonneg a N (w, v))
    simp_rw [hnorm, (hsection _).2]
    exact (integrable_indicator_iff measurableSet_Ioi).2 ((timeWeight_integrable hd).div_const _)
  refine ⟨hi, ?_⟩
  change (∫ p, B p ∂volPair) = _
  rw [integral_prod _ hi]
  simp_rw [(hsection _).2]
  rw [integral_indicator measurableSet_Ioi, integral_div, timeWeight_integral hd]

private theorem input_energy {a N : ℝ} {J : Set ℝ} (hd : 0 < ρ * (a + N))
    (hJ : MeasurableSet J) (hsub : J ⊆ Ioi N) :
    let G := feature rotation a (-(N / 2)) (1 / 4) J
    MemLp G 2 volPair ∧
      (∫ p, ‖G p‖ ^ 2 ∂volPair) ≤
        (Real.sqrt Real.pi / Real.sqrt (ρ * (a + N))) / (2 * ρ) := by
  dsimp only
  obtain ⟨hb, henergy⟩ := input_majorant (N := N) hd
  have hmeas := feature_measurable rotation a (-(N / 2)) (1 / 4) hJ
  have hle (p : ℝ × ℝ) : ‖feature rotation a (-(N / 2)) (1 / 4) J p‖ ^ 2 ≤
      inputDensity a N p := by
    rw [feature_sq rotation rotation_norm]
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ J
    · rw [inputDensity, indicator_of_mem hp,
        indicator_of_mem (show p ∈ Ioi 0 ×ˢ Ioi N from ⟨hp.1, hsub hp.2⟩),
        mul_assoc, ← Real.exp_add, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
      apply le_of_eq
      congr 2
      ring
    · rw [indicator_of_notMem hp]
      exact inputDensity_nonneg a N p
  have hi := hb.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hle p))
  exact ⟨(memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hi,
    (integral_mono hi hb hle).trans_eq henergy⟩

private theorem tail_product (a m N : ℝ) (J : Set ℝ) (ha : 0 < a)
    (hN : 0 ≤ N) (hsub : J ⊆ Ioi N) (p : ℝ × ℝ) :
    tailKernel a m J p =
      ∫ w, feature 1 a (N / 2) (-(1 / 4)) (Ioo 0 m) (w, p.1) *
        feature rotation a (-(N / 2)) (1 / 4) J (w, p.2) := by
  by_cases hu : p.1 ∈ Ioo (0 : ℝ) m
  · by_cases hv : p.2 ∈ J
    · let z := rate a (p.1 + N / 2) + rate a (p.2 + -(N / 2))
      have hz : z = rotation * denom a p.1 p.2 := by
        have hc : conj rotation = -(rotation * Complex.I) := by
          apply Complex.ext <;> simp [rotation, Complex.mul_re, Complex.mul_im]
        dsimp [z]
        simp only [rate, hc, denom, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div,
          Complex.ofReal_ofNat]
        ring
      have hre : 0 < z.re := by
        simp only [z, Complex.add_re, rate_re]
        have hρ : 0 < ρ := by positivity
        have hpos : 0 < a + p.1 + p.2 := by linarith [hu.1, mem_Ioi.mp (hsub hv)]
        linarith only [mul_pos hρ hpos]
      have hi (w : ℝ) :
          feature 1 a (N / 2) (-(1 / 4)) (Ioo 0 m) (w, p.1) *
            feature rotation a (-(N / 2)) (1 / 4) J (w, p.2) =
            (Ioi 0).indicator (fun w : ℝ => rotation * Complex.exp (-z * (w : ℂ))) w := by
        by_cases hw : w ∈ Ioi (0 : ℝ)
        · have hw' : 0 < w := hw
          have hp : (↑(w ^ (-(1 / 4) : ℝ)) : ℂ) * ↑(w ^ (1 / 4 : ℝ)) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.rpow_add hw', neg_add_cancel,
              Real.rpow_zero, Complex.ofReal_one]
          rw [feature, feature,
            indicator_of_mem (show (w, p.1) ∈ Ioi 0 ×ˢ Ioo 0 m from ⟨hw, hu⟩),
            indicator_of_mem (show (w, p.2) ∈ Ioi 0 ×ˢ J from ⟨hw, hv⟩),
            indicator_of_mem hw, one_mul]
          dsimp only
          calc
            _ = rotation * (Complex.exp (-rate a (p.1 + N / 2) * (w : ℂ)) *
                  Complex.exp (-rate a (p.2 + -(N / 2)) * (w : ℂ))) *
                  ((↑(w ^ (-(1 / 4) : ℝ)) : ℂ) * ↑(w ^ (1 / 4 : ℝ))) := by ring
            _ = _ := by rw [hp, mul_one, ← Complex.exp_add]; congr 2; dsimp [z]; ring
        · simp [feature, hw]
      simp_rw [hi]
      rw [tailKernel, indicator_of_mem (show p ∈ Ioo 0 m ×ˢ J from ⟨hu, hv⟩),
        integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_exp_mul_complex_Ioi (show (-z).re < 0 by simpa using hre)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
      have hz0 : z ≠ 0 := by intro h; simp [h] at hre
      have hrot : rotation ≠ 0 := fun h => (by simpa [h] using rotation_norm : False)
      have hden : denom a p.1 p.2 ≠ 0 := fun h => hz0 (by simp [hz, h])
      rw [hz]
      field_simp
    · simp [tailKernel, feature, indicator_apply, hv]
  · simp [tailKernel, feature, hu]

private theorem energy_constant {a m N : ℝ} (h : 0 < a + N) (hm : 0 ≤ m) :
    let H := Real.sqrt Real.pi / Real.sqrt (ρ * (a + N))
    Real.sqrt (m * H) * Real.sqrt (H / (2 * ρ)) =
      Real.sqrt Real.pi * Real.sqrt (m / (a + N)) := by
  dsimp only
  have hρ : 0 < ρ := by positivity
  have hd : 0 < ρ * (a + N) := mul_pos hρ h
  rw [← Real.sqrt_mul (mul_nonneg hm (by positivity)), ← Real.sqrt_mul Real.pi_pos.le]
  congr 1
  have hden : (ρ * (a + N)) * (2 * ρ) = a + N := by
    calc
      _ = 2 * ρ ^ 2 * (a + N) := by ring
      _ = _ := by rw [rotation_sq]; ring
  calc
    _ = m * (Real.sqrt Real.pi / Real.sqrt (ρ * (a + N))) ^ 2 / (2 * ρ) := by ring
    _ = _ := by
      rw [div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hd.le, mul_div_assoc,
        div_div, hden]
      ring

/-- The exact zero-extended Cauchy corner is square integrable and trace class on complex
Lebesgue L². The measurable input tail may have infinite measure and either support may be empty. -/
theorem cauchy_corner_tail_trace (a m N : ℝ) (J : Set ℝ) (ha : 0 < a) (hm : 0 ≤ m)
    (hN : 0 ≤ N) (hJ : MeasurableSet J) (hsub : J ⊆ Ioi N) :
    ∃ (hK : MemLp (tailKernel a m J) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel a m J) hK)),
      traceNorm (integralKernelOp vol (tailKernel a m J) hK) hT ≤
        Real.sqrt Real.pi * Real.sqrt (m / (a + N)) := by
  let F : ℝ × ℝ → ℂ := fun p => feature 1 a (N / 2) (-(1 / 4)) (Ioo 0 m) p.swap
  let G := feature rotation a (-(N / 2)) (1 / 4) J
  have hpos : 0 < a + N := add_pos_of_pos_of_nonneg ha hN
  have hd : 0 < ρ * (a + N) := mul_pos (by positivity) hpos
  obtain ⟨hF', hbF'⟩ := output_energy hd hm
  obtain ⟨hG, hbG⟩ := input_energy hd hJ hsub
  have hF : MemLp F 2 volPair := hF'.comp_measurePreserving measurePreserving_swap
  have hK := tail_memLp (m := m) ha hN hJ hsub
  have hFG := integralKernelOp_comp vol _ F G hK hF hG
    (Eventually.of_forall (tail_product a m N J ha hN hsub))
  have hAF := integralKernelOp_hilbertSchmidt vol F hF
  have hAG := integralKernelOp_hilbertSchmidt vol G hG
  have hprod := isTraceClass_mul_of_isHilbertSchmidt hAF hAG
  refine ⟨hK, hFG ▸ hprod, ?_⟩
  have hbF : (∫ p, ‖F p‖ ^ 2 ∂volPair) ≤
      m * (Real.sqrt Real.pi / Real.sqrt (ρ * (a + N))) :=
    (integral_prod_swap fun p => ‖feature 1 a (N / 2) (-(1 / 4)) (Ioo 0 m) p‖ ^ 2).trans_le hbF'
  let Line := Lp ℂ 2 vol
  let b := (exists_hilbertBasis ℂ Line).choose_spec.choose
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Line := Lp.SecondCountableTopology
  have hb : ⇑b = ((↑) : (exists_hilbertBasis ℂ Line).choose → Line) :=
    (exists_hilbertBasis ℂ Line).choose_spec.choose_spec
  let : Countable (exists_hilbertBasis ℂ Line).choose :=
    (CountableBasisPort.countable_of_orthonormal (hb ▸ b.orthonormal)).to_subtype
  have htrace := traceNorm_mul_le_of_isHilbertSchmidt hAF hAG hprod b
  rw [integralKernelOp_basis_sq vol b, integralKernelOp_basis_sq vol b] at htrace
  calc
    _ = traceNorm (_ * _) hprod := by congr 1
    _ ≤ _ := htrace
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hbF) (Real.sqrt_le_sqrt hbG)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := energy_constant hpos hm

end D5.S3.Analytic.Fourier.CauchyCornerTail
