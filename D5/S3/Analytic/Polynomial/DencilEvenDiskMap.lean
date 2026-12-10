/- GID: D5/S3/Analytic/Polynomial/DencilEvenDiskMap
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generic disk-map and short-arc inequalities used by the Dencil smooth-disk estimate. -/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The quadratic Schwarz estimate for an even disk map gives control on a short real arc.
-/

open Set Filter Complex
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

noncomputable section

private theorem norm_sub_le_of_even_disk_map {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (heven : Function.Even f)
    (hF : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1)
    {p C : ℝ} (hp : p < 1) (hC : 1 + (C * p) ^ 2 / 4 ≤ C)
    {z : ℂ} (hz : ‖z‖ ^ 2 ≤ p) :
    ‖f z - f 0‖ ≤ C * ‖z‖ ^ 2 := by
  let a := f 0
  let b := ‖a‖
  let ρ := ‖z‖ ^ 2
  let D (w : ℂ) := 1 - conj a * f w
  let F (w : ℂ) := (f w - a) / D w
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hzB : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith
  have hb : b < 1 := hF 0 h0
  have hD (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) : D w ≠ 0 := by
    have h : ‖conj a * f w‖ < 1 := by
      rw [norm_mul, norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb.le).trans_lt (hF w hw)
    intro he
    have he' : conj a * f w = 1 := by
      exact (sub_eq_zero.mp (show 1 - conj a * f w = 0 from he)).symm
    rw [he', norm_one] at h
    exact (lt_irrefl _) h
  have hF₀ : F 0 = 0 := by simp [F, a]
  have hFdiff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (hf.sub_const a).div ((differentiableOn_const (c := (1 : ℂ))).sub (hf.const_mul (conj a))) hD
  have hFmap : MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.closedBall (F 0) 1) := by
    intro w hw
    rw [hF₀, Metric.mem_closedBall, dist_zero_right]
    unfold F
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hD w hw))]
    have hIdentity : ‖D w‖ ^ 2 - ‖f w - a‖ ^ 2 =
        (1 - b ^ 2) * (1 - ‖f w‖ ^ 2) := by
      simp only [D, b, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re,
        one_im, mul_re, mul_im, conj_re, conj_im]
      ring
    have h₁ : 0 ≤ 1 - b ^ 2 := by
      have hb₀ : 0 ≤ b := norm_nonneg _
      nlinarith
    have h₂ : 0 ≤ 1 - ‖f w‖ ^ 2 := by nlinarith [hF w hw, norm_nonneg (f w)]
    have h := mul_nonneg h₁ h₂
    rw [← hIdentity, sub_nonneg] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hf₀ := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt
  have hneg' : HasDerivAt f (-deriv f 0) 0 := by
    have hAt : HasDerivAt f (deriv f 0) (-(0 : ℂ)) := by simpa only [neg_zero] using hf₀
    have h := hAt.comp (0 : ℂ) (hasDerivAt_neg 0)
    have hFun : (fun x => f (-x)) = f := funext heven
    simpa only [Function.comp_def, neg_zero, hFun, mul_neg, mul_one] using h
  have hfzero : HasDerivAt f 0 0 := by
    have h : -deriv f 0 = deriv f 0 := hneg'.deriv.symm
    have h' : deriv f 0 = 0 := by linear_combination -h / 2
    simpa only [h'] using hf₀
  have hFzero : HasDerivAt F 0 0 := by
    change HasDerivAt ((fun x => f x - a) / fun x => 1 - conj a * f x) 0 0
    simpa only [zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, zero_div] using
      (hfzero.sub_const a).div ((hfzero.const_mul (conj a)).const_sub 1) (hD 0 h0)
  have hsmall : (fun w => F w - F 0) =o[𝓝 (0 : ℂ)] (fun w => ‖w - (0 : ℂ)‖ ^ (1 : ℕ)) := by
    simp only [sub_zero, pow_one]
    apply Asymptotics.isLittleO_norm_right.mpr
    simpa only [zero_add, smul_zero, sub_zero] using
      (hasDerivAt_iff_isLittleO_nhds_zero.mp hFzero)
  have hS := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hFdiff hFmap hsmall hzB
  have hQ : ‖F z‖ ≤ ρ := by simpa [ρ, hF₀, dist_zero_right] using hS
  have hden : 0 < ‖D z‖ := norm_pos_iff.mpr (hD z hzB)
  have hΔ : ‖f z - a‖ ≤ ρ * ‖D z‖ := by
    unfold F at hQ
    rw [norm_div, div_le_iff₀ hden] at hQ
    exact hQ
  have hA : conj a * a = ((b ^ 2 : ℝ) : ℂ) := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  have hb₀ : 0 ≤ b := norm_nonneg _
  have hb₂ : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hden' : ‖D z‖ ≤ (1 - b ^ 2) + b * ‖f z - a‖ := by
    have hEq : D z = (((1 - b ^ 2 : ℝ)) : ℂ) - conj a * (f z - a) := by
      rw [ofReal_sub, ofReal_one, ← hA]
      unfold D
      ring
    rw [hEq]
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_mul, norm_conj, norm_real, Real.norm_of_nonneg hb₂])
  have hρ : 0 ≤ ρ := sq_nonneg _
  have hρ' : ρ ≤ p := hz
  have hΔ' : (1 - (p) * b) * ‖f z - a‖ ≤ ρ * (1 - b ^ 2) := by
    have h := hΔ.trans (mul_le_mul_of_nonneg_left hden' hρ)
    have hρb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρ' hb₀) (norm_nonneg (f z - a))
    linarith only [h, hρb]
  have hquad : 1 - b ^ 2 ≤ C * (1 - (p) * b) := by
    nlinarith only [sq_nonneg (b - C * (p) / 2), hC]
  have hbden : 0 < 1 - (p) * b := by nlinarith only [hb, mul_le_mul_of_nonneg_right hp.le hb₀]
  apply le_of_mul_le_mul_left _ hbden
  exact hΔ'.trans (by
    convert mul_le_mul_of_nonneg_left hquad hρ using 1
    ring)

private theorem sq_le_short_arc_cos_gap {u : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ 9 / 10) :
    u ^ 2 ≤ (215 / 100) * (1 - Real.cos u) := by
  have h := Real.sin_ge_sub_cube (x := u / 2) (by positivity)
  have h₀ : 0 ≤ u / 2 := by positivity
  have h₁ : u / 2 ≤ (9 / 10)/2 := by linarith
  have h₂ : (u / 2)^2 ≤ ((9 / 10)/2 : ℝ)^2 := by gcongr
  have h₃ : (966/1000) * (u / 2) ≤ Real.sin (u / 2) := by
    have hcoef : (u / 2)^2 / 6 ≤ 34/1000 := by linarith only [h₂]
    have hmul := mul_le_mul_of_nonneg_left hcoef h₀
    nlinarith only [h, hmul]
  have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ (966/1000) * (u / 2)) h₃ 2
  rw [Real.sin_sq_eq_half_sub] at h₄
  ring_nf at h₄
  nlinarith

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
