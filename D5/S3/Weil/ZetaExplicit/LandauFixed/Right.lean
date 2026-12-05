/- GID: D5/S3/Weil/ZetaExplicit/LandauFixed/Right
   generality: G
   mirror-B: D5/B/S3/Weil/ZetaExplicit/LandauFixed/Right
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized Landau right edge isolates its resonant term. -/

import D5.S3.Weil.ZetaExplicit.LandauRightVertical
import Mathlib.Analysis.Normed.Group.Tannery

/-! The normalized Landau right edge isolates its resonant term. -/

namespace D5.S3.Weil.ZetaExplicit.LandauFixed.Right

open Complex Finset MeasureTheory Filter
open scoped ArithmeticFunction
open scoped Topology

open D5.S3.Weil.ZetaExplicit.LandauRightVertical

private noncomputable def wave (g u : ℝ) : ℂ :=
  Complex.exp (((g : ℂ) * I) * u)

private noncomputable def average (g H : ℝ) : ℂ :=
  (∫ u in (1 : ℝ)..H, wave g u) / (H : ℂ)

private theorem norm_average_le_one (g : ℝ) {H : ℝ} (hH : 1 ≤ H) :
    ‖average g H‖ ≤ 1 := by
  have h0 : 0 < H := zero_lt_one.trans_le hH
  have hb := intervalLengthBound (g := g) hH
  rw [average, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  exact (div_le_one h0).mpr (hb.trans (by linarith))

private theorem average_tendsto (g : ℝ) :
    Tendsto (average g) atTop (𝓝 (if g = 0 then 1 else 0)) := by
  by_cases hg : g = 0
  · subst g
    simp only [ite_true]
    have h1 : Tendsto (fun H : ℝ => (1 : ℝ) - H⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0))
    have ht := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
    simpa only [Function.comp_def, Complex.ofReal_one] using ht.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      have hn : (H : ℂ) ≠ 0 := ofReal_ne_zero.mpr hH.ne'
      simp [average, wave]
      field_simp)
  · rw [ite_eq_right hg]
    have hlim : Tendsto (fun H : ℝ => (2 / |g|) * H⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0))
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have hb := oscillatoryBound (V := H) hg
    rw [average, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hb hH.le

private theorem average_series_tendsto (a : ℕ → ℂ) (g : ℕ → ℝ) (ha : Summable fun n => ‖a n‖) :
    Tendsto (fun H : ℝ => ∑' n, a n * average (g n) H) atTop
      (𝓝 (∑' n, if g n = 0 then a n else 0)) := by
  apply tendsto_tsum_of_dominated_convergence ha
  · intro n
    by_cases hg : g n = 0
    · simpa [hg] using tendsto_const_nhds.mul (average_tendsto (g n))
    · simpa [hg] using tendsto_const_nhds.mul (average_tendsto (g n))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH n
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_average_le_one _ hH)


private theorem landau_average_terms {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Tendsto (fun H : ℝ => (∫ t in 1..H, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
      (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I))) /
      (H : ℂ)) atTop
      (𝓝 (∑' n : ℕ, if Real.log x - Real.log (n : ℝ) = 0
        then (landauCoeff x c n : ℂ) else 0)) := by
  have hs : Summable (fun n => ‖(landauCoeff x c n : ℂ)‖) := by
    simpa [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (landauCoeff_nonneg hx.le _)] using coeff_summable x hc
  refine (average_series_tendsto (fun n => (landauCoeff x c n : ℂ))
    (fun n => Real.log x - Real.log (n : ℝ)) hs).congr (fun H => ?_)
  have h := (integralExpansion hx hc H).div_const (H : ℂ)
  rw [← h.tsum_eq]
  refine tsum_congr fun n => ?_
  simp [landauTerm, average, wave, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- The von Mangoldt function extended by zero to noninteger real arguments. -/
noncomputable def realMangoldt (x : ℝ) : ℝ :=
  if x = (⌊x⌋₊ : ℝ) then Λ ⌊x⌋₊ else 0

private theorem diagonal_terms {x c : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, if Real.log x - Real.log (n : ℝ) = 0 then
      (landauCoeff x c n : ℂ) else 0) = (realMangoldt x : ℂ) := by
  have term_zero {n : ℕ} (hn : (n : ℝ) ≠ x) :
      (if Real.log x - Real.log (n : ℝ) = 0 then (landauCoeff x c n : ℂ) else 0) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [landauCoeff]
    · have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      apply ite_eq_right
      rw [sub_eq_zero]
      intro he
      exact hn (Real.log_injOn_pos hnp hx he.symm)
  by_cases h : x = (⌊x⌋₊ : ℝ)
  · rw [tsum_eq_single ⌊x⌋₊, realMangoldt, ite_eq_left h]
    · have hpos : 0 < (⌊x⌋₊ : ℝ) := h ▸ hx
      have hpow : (⌊x⌋₊ : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hpos c).ne'
      have hdiag : (landauCoeff x c ⌊x⌋₊ : ℂ) = (Λ ⌊x⌋₊ : ℂ) := by
        unfold landauCoeff
        have he := congrArg (fun y : ℝ => y ^ c) h
        change x ^ c = (⌊x⌋₊ : ℝ) ^ c at he
        rw [he]
        exact_mod_cast (mul_div_cancel₀ (Λ ⌊x⌋₊) hpow)
      rw [ite_eq_left (sub_eq_zero.mpr (congrArg Real.log h)), hdiag]
    · intro n hn
      exact term_zero (by rw [h]; exact_mod_cast hn)
  · rw [realMangoldt, ite_eq_right h, Complex.ofReal_zero]
    have heq : (fun n : ℕ => if Real.log x - Real.log (n : ℝ) = 0 then
        (landauCoeff x c n : ℂ) else 0) = fun _ => 0 := by
      funext n
      apply term_zero
      intro hx_n
      apply h
      rw [← hx_n, Nat.floor_natCast]
    rw [heq, tsum_zero]

/-- The normalized right edge retains precisely the zero-frequency Mangoldt coefficient. -/
theorem normalized_right_limit {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Tendsto (fun H : ℝ => (∫ t in 1..H, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
      (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I))) /
      (H : ℂ)) atTop (𝓝 (realMangoldt x : ℂ)) := by
  rw [← diagonal_terms (c := c) hx]
  exact landau_average_terms hx hc

end D5.S3.Weil.ZetaExplicit.LandauFixed.Right
