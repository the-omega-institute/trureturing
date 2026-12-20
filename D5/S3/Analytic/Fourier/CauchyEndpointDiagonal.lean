/- GID: D5/S3/Analytic/Fourier/CauchyEndpointDiagonal
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyEndpointDiagonal
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Exact diagonal integral and endpoint finite part of the continued Cauchy kernel. -/

import D5.S3.Analytic.Fourier.CauchyCompoundMoment
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The inward endpoint of the continued Cauchy diagonal integral -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.Fourier.CauchyEndpointDiagonal

open Filter MeasureTheory Real Set
open scoped Topology
open CauchyCompoundMoment (continuedCauchy)

private theorem integral_reciprocal_product {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫ w : ℝ in Ioi 0, ((w + p) * (w + q))⁻¹) = log (q / p) / (q - p) := by
  have hq : 0 < q := hp.trans hpq
  have hgap : 0 < q - p := sub_pos.mpr hpq
  let F (w : ℝ) := (log (w + p) - log (w + q)) / (q - p)
  have hderiv (w : ℝ) (hw : w ∈ Ici (0 : ℝ)) :
      HasDerivAt F (((w + p) * (w + q))⁻¹) w := by
    have hw' : 0 ≤ w := hw
    have hwp : 0 < w + p := by positivity
    have hwq : 0 < w + q := by positivity
    have h := (((hasDerivAt_id w).add_const p).log hwp.ne').sub
      (((hasDerivAt_id w).add_const q).log hwq.ne')
    have heq : (1 / (w + p) - 1 / (w + q)) / (q - p) =
        ((w + p) * (w + q))⁻¹ := by
      field_simp [hwp.ne', hwq.ne', hgap.ne']
      ring
    rw [← heq]
    exact h.div_const (q - p)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := ((tendsto_log_comp_add_sub_log (q - p)).comp
      (tendsto_atTop_add_const_right atTop p tendsto_id)).neg.div_const (q - p)
    simp only [neg_zero, zero_div] at h
    convert h using 1
    ext w
    simp only [F, Function.comp_apply, id_eq, neg_sub, show w + p + (q - p) = w + q by ring]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun w hw => by
    have hw' : 0 < w := hw
    positivity) hlim, zero_sub]
  simp only [F, zero_add, log_div hq.ne' hp.ne']
  ring

/-- The diagonal of the literal continued kernel, including the inward endpoint. -/
theorem continuedCauchy_diag_eq_log {N δ u : ℝ} (hδ : 0 ≤ δ) (hδN : δ < N) (hu : 0 < u) :
    continuedCauchy N (N - δ) u u = log ((2 * N + u - δ) / (u + δ)) / (2 * N - 2 * δ) := by
  unfold continuedCauchy
  have hp : N - (N - δ) + u = u + δ := by ring
  have hq : N + (N - δ) + u = 2 * N + u - δ := by ring
  rw [hp, hq, integral_reciprocal_product (by linarith : 0 < u + δ) (by linarith)]
  congr 1
  ring

/-- Lebesgue integral of the actual continued Cauchy diagonal on the open window. -/
def diagonalIntegral (N m δ : ℝ) : ℝ :=
  ∫ u in Ioo 0 m, continuedCauchy N (N - δ) u u

private theorem integral_shifted_log (m a : ℝ) :
    (∫ u in (0 : ℝ)..m, log (u + a)) =
      (m + a) * log (m + a) - a * log a - m := by
  rw [intervalIntegral.integral_comp_add_right, integral_log, zero_add]
  ring

/-- The explicit antiderivative at both shifts, including the zero offset. -/
theorem diagonalIntegral_eq {N δ m : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) (hδN : δ < N) :
    diagonalIntegral N m δ =
      ((m + (2 * N - δ)) * log (m + (2 * N - δ)) -
        (2 * N - δ) * log (2 * N - δ) - ((m + δ) * log (m + δ) - δ * log δ)) /
          (2 * N - 2 * δ) := by
  let a := 2 * N - δ
  let f (u : ℝ) := log (u + a) - log (u + δ)
  have hlog (c : ℝ) : IntervalIntegrable (fun u : ℝ => log (u + c)) volume 0 m := by
    simpa only [add_sub_cancel_right] using
      (intervalIntegral.intervalIntegrable_log' (a := 0 + c) (b := m + c)).comp_add_right c
  rw [diagonalIntegral, show (∫ u in Ioo 0 m, continuedCauchy N (N - δ) u u) =
      ∫ u in Ioo 0 m, f u / (2 * N - 2 * δ) by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have h₁ : 0 < u + a := by dsimp [a]; linarith [hu.1]
    have h₂ : 0 < u + δ := add_pos_of_pos_of_nonneg hu.1 hδ
    rw [continuedCauchy_diag_eq_log hδ hδN hu.1,
      show 2 * N + u - δ = u + a by dsimp [a]; ring, log_div h₁.ne' h₂.ne']]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.le,
    intervalIntegral.integral_div, intervalIntegral.integral_sub (hlog a) (hlog δ),
    integral_shifted_log, integral_shifted_log]
  dsimp [a]
  ring

private theorem endpoint_numerator {d m : ℝ} (hd : 0 < d) (hm : 0 < m) :
    (m + d) * log (m + d) - d * log d - m * log m =
      m * log (1 + d / m) + d * log (1 + m / d) := by
  have hm' : 1 + d / m = (m + d) / m := by field_simp
  have hd' : 1 + m / d = (m + d) / d := by
    field_simp
    exact add_comm d m
  rw [hm', hd', log_div (add_pos hm hd).ne' hm.ne', log_div (add_pos hm hd).ne' hd.ne']
  ring

/-- The endpoint diagonal integral is the logarithmic moment divided by twice the cutoff. -/
theorem diagonalIntegral_zero {N m : ℝ} (hN : 0 < N) (hm : 0 < m) :
    diagonalIntegral N m 0 =
      (m * log (1 + 2 * N / m) + 2 * N * log (1 + m / (2 * N))) / (2 * N) := by
  simpa only [sub_zero, add_zero, mul_zero, zero_mul] using
    (diagonalIntegral_eq hm le_rfl hN).trans (congrArg (fun x : ℝ => x / (2 * N - 2 * 0))
      (by simpa only [sub_zero, add_zero, mul_zero, zero_mul] using
        endpoint_numerator (show 0 < 2 * N by positivity) hm))

private def xlogxError (a x : ℝ) : ℝ :=
  (a + x) * log (a + x) - a * log a - x * (1 + log a)

private theorem abs_xlogxError_le {a x : ℝ} (ha : 0 < a) (hax : 0 < a + x) :
    |xlogxError a x| ≤ x ^ 2 / a := by
  have hr := div_pos hax ha
  have heq : xlogxError a x = (a + x) * log ((a + x) / a) - x := by
    rw [xlogxError, log_div hax.ne' ha.ne']
    ring
  have hlow := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hr) hax.le
  have hupp := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) hax.le
  have h₁ : (a + x) * (1 - ((a + x) / a)⁻¹) = x := by
    field_simp [ha.ne', hax.ne']
    ring
  have h₂ : (a + x) * ((a + x) / a - 1) = x + x ^ 2 / a := by
    field_simp [ha.ne']
    ring
  rw [h₁] at hlow
  rw [h₂] at hupp
  rw [heq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

open Asymptotics in
/-- The loss of diagonal integral has the logarithmic and finite coefficients of the
    inward endpoint expansion, with a quantitative right-hand remainder. -/
theorem diagonalIntegral_loss_isBigO {N m : ℝ} (hN : 0 < N) (hm : 0 < m) :
    let d := 2 * N
    let I0 := m * log (1 + d / m) + d * log (1 + m / d)
    (fun δ : ℝ => diagonalIntegral N m 0 - diagonalIntegral N m δ -
      (δ * log (N / δ) / d +
        δ * ((1 + log (m / N) + log (1 + m / d)) / d - 2 * I0 / d ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun δ => δ ^ 2 * (1 + log (N / δ))) := by
  intro d I0
  let K := 1 + log (m / N) + log (1 + m / d)
  let C := (m + d)⁻¹ + d⁻¹ + m⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine isBigO_iff.mpr ⟨(4 / d ^ 2) * (1 + |K - 2 * I0 / d|) + (2 / d) * C, ?_⟩
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < N / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos hN))
  filter_upwards [self_mem_nhdsWithin, hnear] with δ hδ hsmall
  have hδ' : 0 < δ := hδ
  have hδN : δ < N := by linarith
  have hden : 0 < d - 2 * δ := by dsimp [d]; linarith
  have hden' : d / 2 ≤ d - 2 * δ := by dsimp [d]; linarith
  let L := log (N / δ)
  let E := xlogxError (m + d) (-δ) - xlogxError d (-δ) - xlogxError m δ
  have hL : 0 ≤ L := log_nonneg ((le_div_iff₀ hδ').mpr (by linarith))
  have hE : |E| ≤ C * δ ^ 2 := calc
    |E| ≤ |xlogxError (m + d) (-δ)| + |xlogxError d (-δ)| + |xlogxError m δ| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ (-δ) ^ 2 / (m + d) + (-δ) ^ 2 / d + δ ^ 2 / m :=
      add_le_add (add_le_add
        (abs_xlogxError_le (by positivity) (by linarith))
        (abs_xlogxError_le hd (by linarith))) (abs_xlogxError_le hm (by linarith))
    _ = C * δ ^ 2 := by dsimp [C]; ring
  have hzero : diagonalIntegral N m 0 = I0 / d := diagonalIntegral_zero hN hm
  have hshift : diagonalIntegral N m δ = (I0 - δ * (L + K) + E) / (d - 2 * δ) := by
    have hI := endpoint_numerator hd hm
    have hdm : log (1 + m / d) = log (m + d) - log d := by
      rw [show 1 + m / d = (m + d) / d by field_simp [hd.ne'] <;> ring,
        log_div (add_pos hm hd).ne' hd.ne']
    change _ = (I0 - δ * (L + K) + E) / (d - 2 * δ)
    rw [diagonalIntegral_eq hm hδ'.le hδN]
    change _ / (d - 2 * δ) = _
    congr 1
    change (m + (d - δ)) * log (m + (d - δ)) - (d - δ) * log (d - δ) -
      ((m + δ) * log (m + δ) - δ * log δ) = _
    dsimp only [I0, L, K, E, xlogxError]
    rw [log_div hN.ne' hδ'.ne', log_div hm.ne' hN.ne', ← hI, hdm]
    rw [show m + d + -δ = m + (d - δ) by ring, show d + -δ = d - δ by ring]
    ring
  have hid : I0 / d - (I0 - δ * (L + K) + E) / (d - 2 * δ) -
      (δ * L / d + δ * (K / d - 2 * I0 / d ^ 2)) =
        (2 * δ ^ 2 * (L + (K - 2 * I0 / d))) / (d * (d - 2 * δ)) -
          E / (d - 2 * δ) := by
    field_simp [hd.ne', hden.ne']
    ring_nf
    have hden'' : d - δ * 2 ≠ 0 := by linarith
    field_simp [hden'']
    ring
  have hratio : (d - 2 * δ)⁻¹ ≤ 2 / d := by
    rw [inv_eq_one_div, div_le_div_iff₀ hden hd]
    linarith
  have hterm : |L + (K - 2 * I0 / d)| ≤ (1 + |K - 2 * I0 / d|) * (1 + L) := by
    have h := (abs_add_le L (K - 2 * I0 / d))
    rw [abs_of_nonneg hL] at h
    nlinarith [mul_nonneg (abs_nonneg (K - 2 * I0 / d)) hL]
  change ‖diagonalIntegral N m 0 - diagonalIntegral N m δ -
    (δ * L / d + δ * (K / d - 2 * I0 / d ^ 2))‖ ≤ _
  rw [hzero, hshift, hid, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ δ ^ 2 * (1 + L) by positivity)]
  calc
    _ ≤ |2 * δ ^ 2 * (L + (K - 2 * I0 / d)) / (d * (d - 2 * δ))| +
        |E / (d - 2 * δ)| := abs_sub _ _
    _ = (2 * δ ^ 2 * |L + (K - 2 * I0 / d)|) * d⁻¹ * (d - 2 * δ)⁻¹ +
        |E| * (d - 2 * δ)⁻¹ := by
      rw [abs_div, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ 2 * δ ^ 2 by positivity),
        abs_of_pos (mul_pos hd hden), abs_of_pos hden, div_eq_mul_inv, mul_inv,
        ← mul_assoc, div_eq_mul_inv]
      rw [div_eq_mul_inv]
    _ ≤ (2 * δ ^ 2 * ((1 + |K - 2 * I0 / d|) * (1 + L))) * d⁻¹ * (2 / d) +
        (C * δ ^ 2) * (2 / d) := by gcongr
    _ ≤ ((4 / d ^ 2) * (1 + |K - 2 * I0 / d|) + (2 / d) * C) *
        (δ ^ 2 * (1 + L)) := by
      have h := mul_nonneg (show 0 ≤ (2 / d) * C * δ ^ 2 by positivity) hL
      simp only [div_eq_mul_inv, ← inv_pow] at h ⊢
      nlinarith

end D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
