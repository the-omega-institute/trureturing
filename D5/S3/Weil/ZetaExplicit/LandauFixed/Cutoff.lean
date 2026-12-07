/- GID: D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaExplicit/LandauFixed/Cutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The inclusive positive zero sum has a signed fixed-base Landau limit. -/

import D5.S3.Weil.ZetaExplicit.LandauUniformCutoff
import D5.S3.Weil.ZetaExplicit.LandauFixed.Vertical
import D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer
import D5.S3.Zeros.GRH
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The inclusive positive zero sum has a signed fixed-base Landau limit. -/

namespace D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff

open Complex Set MeasureTheory Filter
open scoped Topology
open scoped Real
open Zeta23 Zeta23.Analytic
open ConjectureMachines.Semantics.Riemann.VonMangoldtCount
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder
open D5.S3.Weil.DirichletPolynomialMeanSquare
open ConjectureMachines.Semantics.Riemann.HorizontalBounds

open D5.S3.Weil.ZetaExplicit.LandauUniformCutoff
open D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer

private theorem shifted_log_sq_div_tendsto (a : ℝ) :
    Tendsto (fun H : ℝ => Real.log (H + a) ^ 2 / H) atTop (𝓝 0) := by
  have hlog : Tendsto (fun H : ℝ => Real.log H ^ 2 / H) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s := 1) 2 one_pos).tendsto_div_nhds_zero
  have hshift : Tendsto (fun H : ℝ => H + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have hratio : Tendsto (fun H : ℝ => 1 + a * H⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (hinv.const_mul a).const_add 1
  have ht := (hlog.comp hshift).mul hratio
  simp only [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-a))] with H hH
  have hn₀ : H ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hH).ne'
  have hn₁ : H + a ≠ 0 := by
    have : -a < H := (le_max_right _ _).trans_lt hH
    exact ne_of_gt (by linarith)
  change Real.log (H + a) ^ 2 / (H + a) * (1 + a * H⁻¹) = _
  field_simp

private theorem shifted_log_div_tendsto (a : ℝ) :
    Tendsto (fun H : ℝ => Real.log (H + a) / H) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (shifted_log_sq_div_tendsto a)
  have hlog : Tendsto (fun H : ℝ => Real.log (H + a)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  filter_upwards [hlog.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with H hL hH
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hH.le)]
  exact div_le_div_of_nonneg_right (by nlinarith) hH.le

private theorem divide_atTop {g : ℝ → ℂ} {c : ℂ}
    (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto (fun H : ℝ => g H / (H : ℂ)) atTop (𝓝 0) := by
  have hi := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
    (tendsto_inv_atTop_zero : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0))
  simpa [Function.comp_def, div_eq_mul_inv] using hg.mul hi

private theorem normalized_rectangle_edges (g : ℂ → ℂ) (U H : ℝ) :
    RectangleIntegral' g ((-1 / 4 : ℂ) + I) (2 + U * I) / (H : ℂ) =
      (1 / (2 * (Real.pi : ℂ) * I)) *
      ((∫ σ in (-1 / 4 : ℝ)..2, g ((σ : ℂ) + I)) / (H : ℂ) -
        (∫ σ in (-1 / 4 : ℝ)..2, g ((σ : ℂ) + U * I)) / (H : ℂ) +
        I * ((∫ t in (1 : ℝ)..U, g (2 + t * I)) / (H : ℂ)) -
        I * ((∫ t in (1 : ℝ)..U, g ((-1 / 4 : ℂ) + t * I)) / (H : ℂ))) := by
  have hzre : ((-1 / 4 : ℂ) + I).re = -1 / 4 := by norm_num
  have hzim : ((-1 / 4 : ℂ) + I).im = 1 := by norm_num
  have hwre : (2 + (U : ℂ) * I).re = 2 := by simp
  have hwim : (2 + (U : ℂ) * I).im = U := by simp
  unfold RectangleIntegral' RectangleIntegral HIntegral VIntegral
  simp only [hzre, hzim, hwre, hwim, ofReal_one, one_mul, smul_eq_mul, ofReal_ofNat]
  have hc : ((-1 / 4 : ℝ) : ℂ) = (-1 / 4 : ℂ) := by push_cast; rfl
  simp only [hc]
  ring

/-- Landau's fixed-base coefficient for the positive zero sum through an inclusive cutoff.
The frozen classical RH theorem puts the positive zeros on the critical line, giving the
factor `sqrt x` when converting `x ^ ρ` to an ordinate phase. -/
theorem actual_fixed_phase_tendsto {x : ℝ} (hx : 1 < x) :
    Tendsto (fun H : ℝ =>
      (∑ j ∈ positiveCutoff riemannHypothesis H,
        (zeroMult j.val : ℂ) * phase (ordinate j) (Real.log x)) / (H : ℂ)) atTop
      (𝓝 (-(Vertical.realMangoldt x : ℂ) /
        (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ)))) := by
  let rh := riemannHypothesis
  change Tendsto (fun H : ℝ => cutoffScore rh H (Real.log x) / (H : ℂ)) atTop
    (𝓝 (-(Vertical.realMangoldt x : ℂ) /
      (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))))
  have hx0 : 0 < x := zero_lt_one.trans hx
  let C : ℂ := Vertical.realMangoldt x
  let W : ℂ := Real.sqrt x
  let g (s : ℂ) := (x : ℂ) ^ s * logDeriv riemannZeta s
  obtain ⟨A, hA, htop⟩ := norm_horizontal_integral_at_good_height rh
  choose height hlo hhi hno htopBound using htop
  let j (H : ℝ) := max 7 ⌈H⌉₊
  let U (H : ℝ) := height (j H) (le_max_left _ _)
  have hjge (H : ℝ) : H ≤ (j H : ℝ) :=
    (Nat.le_ceil H).trans (by exact_mod_cast (le_max_right 7 ⌈H⌉₊))
  have hUge (H : ℝ) : H ≤ U H := (hjge H).trans (hlo _ _)
  have hUt : Tendsto U atTop atTop := tendsto_atTop_mono hUge tendsto_id
  have hjlo (H : ℝ) : (7 : ℝ) ≤ j H := by exact_mod_cast le_max_left 7 ⌈H⌉₊
  have hjhi {H : ℝ} (hH : 7 ≤ H) : (j H : ℝ) < H + 1 := by
    have hc : 7 ≤ ⌈H⌉₊ := by exact_mod_cast hH.trans (Nat.le_ceil H)
    simpa [j, max_eq_right hc] using Nat.ceil_lt_add_one (by linarith : 0 ≤ H)
  have hUle {H : ℝ} (hH : 7 ≤ H) : U H ≤ H + 2 := by
    have hp : U H ≤ (j H : ℝ) + 1 := hhi _ _
    linarith [hjhi hH]
  have hRatio : Tendsto (fun H : ℝ => U H / H) atTop (𝓝 1) := by
    have hb : Tendsto (fun H : ℝ => 1 + 2 * H⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa using (hinv.const_mul 2).const_add 1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_ge_atTop (7 : ℝ)] with H hH
      exact (one_le_div (by linarith : 0 < H)).mpr (hUge H)
    · filter_upwards [eventually_ge_atTop (7 : ℝ)] with H hH
      have hp : 0 < H := by linarith
      calc
        _ ≤ (H + 2) / H := div_le_div_of_nonneg_right (hUle hH) hp.le
        _ = _ := by field_simp
  have hRatioC : Tendsto (fun H : ℝ => (U H : ℂ) / (H : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hRatio
  have rescale {J : ℝ → ℂ} {z : ℂ}
      (ht : Tendsto (fun H : ℝ => J H / (H : ℂ)) atTop (𝓝 z)) :
      Tendsto (fun H : ℝ => J (U H) / (H : ℂ)) atTop (𝓝 z) := by
    have hh := (ht.comp hUt).mul hRatioC
    simp only [mul_one, Function.comp_def] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (7 : ℝ)] with H hH
    have hU₀ : (U H : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hUge H] : 0 < U H).ne'
    field_simp
  have hB : Tendsto (fun H : ℝ =>
      (∫ σ in (-1 / 4 : ℝ)..2, g ((σ : ℂ) + I)) / (H : ℂ)) atTop (𝓝 0) :=
    divide_atTop tendsto_const_nhds
  have hT : Tendsto (fun H : ℝ =>
      (∫ σ in (-1 / 4 : ℝ)..2, g ((σ : ℂ) + U H * I)) / (H : ℂ)) atTop (𝓝 0) := by
    let K := A * (2 + 1 / 4) * x ^ (2 : ℝ)
    have hK : 0 ≤ K := by positivity
    have hh := (shifted_log_sq_div_tendsto 4).const_mul K
    simp only [mul_zero] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [eventually_ge_atTop (7 : ℝ)] with H hH
    have hH0 : 0 < H := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH0]
    have hb := htopBound (j H) (le_max_left _ _) (c := 2) hx (by norm_num) le_rfl
    change ‖∫ σ in (-1 / 4 : ℝ)..2,
        (x : ℂ) ^ ((σ : ℂ) + U H * I) * (-logDeriv riemannZeta ((σ : ℂ) + U H * I))‖ ≤ _ at hb
    simp only [mul_neg, intervalIntegral.integral_neg, norm_neg] at hb
    have hlog : Real.log ((j H : ℝ) + 3) ≤ Real.log (H + 4) := by
      exact Real.log_le_log (by linarith [hjlo H]) (by linarith [hjhi hH])
    have hlog0 : 0 ≤ Real.log ((j H : ℝ) + 3) :=
      Real.log_nonneg (by linarith [hjlo H])
    calc
      _ ≤ (K * Real.log ((j H : ℝ) + 3) ^ 2) / H := div_le_div_of_nonneg_right hb hH0.le
      _ ≤ (K * Real.log (H + 4) ^ 2) / H :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog0 hlog 2) hK) hH0.le
      _ = _ := by ring
  have hR : Tendsto (fun H : ℝ =>
      (∫ t in (1 : ℝ)..U H, g (2 + t * I)) / (H : ℂ)) atTop (𝓝 (-C)) := by
    refine rescale (J := fun H => ∫ t in (1 : ℝ)..H, g (2 + t * I)) ?_
    have hh := (Vertical.normalized_right_limit (c := 2) hx0 (by norm_num)).neg
    simpa only [g, C, ofReal_ofNat, neg_div, logDeriv_apply, mul_neg,
      intervalIntegral.integral_neg, neg_neg] using hh
  have hL : Tendsto (fun H : ℝ =>
      (∫ t in (1 : ℝ)..U H, g ((-1 / 4 : ℂ) + t * I)) / (H : ℂ)) atTop (𝓝 0) := by
    refine rescale (J := fun H => ∫ t in (1 : ℝ)..H, g ((-1 / 4 : ℂ) + t * I)) ?_
    have hh := (Vertical.normalized_left_limit hx).neg
    simpa only [g, mul_neg, intervalIntegral.integral_neg, neg_div, neg_neg, neg_zero] using hh
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hRect := (((hB.sub hT).add (hR.const_mul I)).sub (hL.const_mul I)).const_mul
    (1 / (2 * (Real.pi : ℂ) * I))
  have hnormLimit : (1 / (2 * (Real.pi : ℂ) * I)) * (0 - 0 + I * (-C) - I * 0)
      = -C / (2 * (Real.pi : ℂ)) := by
    field_simp [hπ, I_ne_zero]
    ring
  rw [hnormLimit] at hRect
  have hNear : Tendsto (fun H : ℝ => W * cutoffScore rh (U H) (Real.log x) / (H : ℂ))
      atTop (𝓝 (-C / (2 * (Real.pi : ℂ)))) := by
    refine hRect.congr' ?_
    filter_upwards [eventually_ge_atTop (7 : ℝ)] with H hH
    have hU1 : 1 ≤ U H := by linarith [hUge H]
    have hEq := landau_rectangle_eq_actual_cutoff rh hx (c := 2) (by norm_num) hU1 (hno _ _)
    rw [zeta_cutoff_power_eq rh hx0] at hEq
    change RectangleIntegral' g ((-1 / 4 : ℂ) + I) (2 + U H * I) =
      W * cutoffScore rh (U H) (Real.log x) at hEq
    rw [← hEq, normalized_rectangle_edges]
  have hW : W ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hx0).ne'
  have hNear' : Tendsto (fun H : ℝ => cutoffScore rh (U H) (Real.log x) / (H : ℂ)) atTop
      (𝓝 (-C / (2 * (Real.pi : ℂ) * W))) := by
    have hh := hNear.const_mul W⁻¹
    have hlim : W⁻¹ * (-C / (2 * (Real.pi : ℂ))) = -C / (2 * (Real.pi : ℂ) * W) := by
      field_simp [hW, hπ]
    rw [hlim] at hh
    refine hh.congr (fun H => ?_)
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hW, one_mul]
  obtain ⟨D, hD, htransfer⟩ := cutoffScore_sub_bound rh
  have hDelta : Tendsto (fun H : ℝ =>
      (cutoffScore rh (U H) (Real.log x) - cutoffScore rh H (Real.log x)) / (H : ℂ))
      atTop (𝓝 0) := by
    have hh := (shifted_log_div_tendsto 9).const_mul D
    simp only [mul_zero] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [eventually_ge_atTop (7 : ℝ)] with H hH
    have hp : 0 < H := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (htransfer (by linarith) (hUge H) (hUle hH)) hp.le
  have hh := hNear'.sub hDelta
  simp only [sub_zero] at hh
  refine hh.congr (fun H => ?_)
  simp only [← sub_div, sub_sub_cancel]

end D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff
