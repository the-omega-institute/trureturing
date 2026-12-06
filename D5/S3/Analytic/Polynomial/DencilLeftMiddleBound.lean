/- GID: D5/S3/Analytic/Polynomial/DencilLeftMiddleBound
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLeftMiddleBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil’s strict endpoint comparison through three quarters at large odd degree. -/

module

public import D5.S3.Analytic.Polynomial.DencilNormalizedCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothDisk
import all D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients
import all D5.S3.Analytic.Polynomial.DencilOscillatoryComparison
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import all D5.S3.Analytic.Polynomial.DencilLimitingSecant
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Combining the smooth and oscillatory estimates gives the strict endpoint comparison on `(-1, 3/4]`.
-/

open Set Filter MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

public noncomputable section

private theorem abs_smooth_error_le_of_nonneg_x {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 115 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤ (53 / 10) * ((1 - t) / k) := by
  let r := complexBetaAngle (u : ℂ)
  let J := fun f => betaRadialMoment f r (fun _ => 1)
  let W := fun f => betaRadialMoment f r (fun s => 1 - (s : ℂ))
  let T := fun f => betaRadialMoment f r (fun s => (s : ℂ))
  let g := normalizedBetaG t k
  let L := limitingBetaG t
  let η := normalizedBetaError t k
  let d : ℂ := betaD t k
  let e := (1 - t) / (k : ℝ)
  let b : ℝ := 23 / 10
  have hk₀ : 0 < k := by omega
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hδ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hs' : 33 / 50 ≤ Real.sin u := by
    have hcs : Real.cos u ^ 2 ≤ (3 / 4) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 33 / 50 + Real.sin u by positivity)
    nlinarith only [hcs, hsq, Real.sin_sq_add_cos_sq u]
  have hr : r.im ≠ 0 := by
    dsimp [r]
    rw [complexBetaAngle_real_im]
    exact neg_ne_zero.mpr hs.ne'
  have hUnit : ‖r‖ = 1 := norm_complexBetaAngle_real u
  have hslit (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ((s : ℂ) * r).re ∨ ((s : ℂ) * r).im ≠ 0 := by
    rcases hs.eq_or_lt with h | h
    · simp [← h]
    · exact .inr (by simpa [mul_im] using mul_ne_zero h.ne' hr)
  have hden (s : ℝ) : (33 / 50 : ℝ) ≤ ‖1 + (s : ℂ) * r‖ := by
    rw [mul_comm]
    exact radial_denominator_of_real_angle hc s
  have hden' (s a : ℝ) : (33 / 50 : ℝ) ≤ ‖1 + (s : ℂ) * r * (a : ℂ)‖ := by
    rw [mul_right_comm, ← ofReal_mul]
    exact hden (s * a)
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ) * r‖ = s := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs, hUnit, mul_one]
  have hη (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖η ((s : ℂ) * r)‖ ≤ b * e * s := by
    have h := norm_normalizedBetaError_le_of_radial_denominator ht ht₁ hk₀ (hslit s hs.1)
      (by norm_num) (by norm_num) (fun a _ => hden' s a)
    rw [hnorm s hs.1] at h
    refine h.trans ?_
    change e * (s / ‖1 + (s : ℂ) * r‖ / (33 / 50)) ≤ b * e * s
    calc
      _ ≤ e * (s / (33 / 50) / (33 / 50)) := by
        gcongr
        · exact hs.1
        · exact hden s
      _ = (1 / (33 / 50 : ℝ) ^ 2) * e * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num [b]) he) hs.1
  have hprofile (p s : ℝ) (hp : -2 ≤ p) (hp₀ : p ≤ 0) :
      ‖(1 + (s : ℂ) * r) ^ (p : ℂ)‖ ≤ (33 / 50 : ℝ) ^ p := by
    rw [norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (hden s) hp₀
  have hL (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) : ‖L ((s : ℂ) * r)‖ ≤ 152 / 100 := by
    refine (hprofile (t - 1) s (by linarith) (by linarith)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (33 / 50 : ℝ))
      (by norm_num) (show (-1 : ℝ) ≤ t - 1 by linarith)).trans ?_
    rw [Real.rpow_neg_one]
    norm_num
  have hLd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖L ((s : ℂ) * r) - 1‖ ≤ (b * (1 - t)) * s := by
    have hPr := radial_cpow_primitive (hslit s hs.1) (t - 1)
    change _ = L ((s : ℂ) * r) - 1 at hPr
    rw [← hPr, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr ht₁), neg_sub, hnorm s hs.1]
    have hM : ‖betaRadialMoment (limitingBetaG (t - 1)) ((s : ℂ) * r) (fun _ => 1)‖ ≤ b := by
      apply (norm_radial_moment_le (w := fun _ => 1) (B := fun _ => b)
        continuous_const continuous_const (by simp) ?_).trans_eq (by simp)
      intro v _
      unfold limitingBetaG
      rw [← mul_assoc, ← ofReal_mul]
      refine (hprofile (t - 1 - 1) (v * s) (by linarith) (by linarith)).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (33 / 50 : ℝ))
        (by norm_num) (show (-2 : ℝ) ≤ t - 1 - 1 by linarith)).trans ?_
      rw [Real.rpow_neg (by norm_num : 0 ≤ (33 / 50 : ℝ))]
      norm_num [b]
    calc
      _ ≤ (1 - t) * s * b := mul_le_mul_of_nonneg_left hM (mul_nonneg hδ hs.1)
      _ = _ := by ring
  obtain ⟨hJL, _, hCenter⟩ := norm_limiting_moments_of_bounds (.inr hr) hL hLd
  have hw : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
  have hw₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have he' : Continuous (fun s : ℝ => b * e * s) := continuous_id.const_mul _
  have hJη : ‖J η‖ ≤ b * e / 2 := by
    have h := norm_radial_moment_le (w := fun _ => 1) continuous_const he' (by simp) hη
    simp only [one_mul] at h
    rw [show (∫ s : ℝ in 0..1, b * e * s) = b * e * (∫ s : ℝ in 0..1, s) from
      intervalIntegral.integral_const_mul (b * e) id, integral_id] at h
    exact h.trans_eq (by norm_num; ring)
  have hWη : ‖W η‖ ≤ b * e / 6 := by
    have h := norm_radial_moment_le hw he' hw₀ hη
    rw [show (fun s : ℝ => (1 - s) * (b * e * s)) = fun s => (b * e) * (s - s ^ 2) by
          funext s
          ring, intervalIntegral.integral_const_mul] at h
    have hInt : (∫ s : ℝ in 0..1, s - s ^ 2) = 1 / 6 := by
      rw [intervalIntegral.integral_sub
        (f := fun s : ℝ => s) (g := fun s : ℝ => s ^ 2)
        (continuous_id.intervalIntegrable (μ := volume) 0 1)
        ((continuous_id.pow 2).intervalIntegrable (μ := volume) 0 1), integral_id, integral_pow]
      norm_num
    rw [hInt] at h
    norm_num at h
    simpa only [W, ofReal_sub, ofReal_one] using h.trans_eq (by ring)
  have hTη : ‖T η‖ ≤ b * e / 3 := by
    have h := norm_radial_moment_le (w := fun s => s) continuous_id he' (fun _ hs => hs.1) hη
    rw [show (fun s : ℝ => s * (b * e * s)) = fun s => (b * e) * s ^ 2 by
          funext s
          ring, intervalIntegral.integral_const_mul, integral_pow] at h
    norm_num at h
    exact h.trans_eq (by ring)
  have hWg : ‖W g‖ ≤ (154 / 100) / 2 := by
    have h := norm_radial_moment_le hw (continuous_const (y := (154 / 100 : ℝ))) hw₀
      (fun s hs' => norm_oscillatoryG_radial_real ht ht₁ hk hs.ne' hc hs')
    rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at h
    simpa only [W, ofReal_sub, ofReal_one, mul_comm, div_eq_mul_inv, one_mul] using h
  have hEInt := radial_error_integrable_of_bound ht ht₁ (.inr hr) (exp_ne_zero _)
    (B := b * e) (fun s hsv => (hη s (Ioo_subset_Icc_self hsv)).trans
      (mul_le_of_le_one_right (by positivity) hsv.2.le))
  have hExact := smooth_error_eq_of_radial_integrable ht ht₁ hs.ne' (.inr hr) hEInt
  let A := r * T η
  let B := J η * conj (W g)
  let E := d * J L * conj (W η)
  let F := (t : ℂ) * d * (d - 1) * (J L * conj (W L) - (1 / 2 : ℂ))
  have hd : ‖d‖ ≤ 1 := by
    dsimp [d]
    rw [norm_real, Real.norm_of_nonneg (by unfold betaD; positivity)]
    exact (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hA : ‖A‖ ≤ b * e / 3 := by simpa [A, hUnit] using hTη
  have hB : ‖B‖ ≤ (b * e / 2) * ((154 / 100) / 2) := by
    simp only [B, norm_mul, norm_conj]
    gcongr
  have hE : ‖E‖ ≤ (152 / 100) * (b * e / 6) := by
    simp only [E, norm_mul, norm_conj]
    have h := mul_le_mul hd hJL (norm_nonneg _) zero_le_one
    rw [one_mul] at h
    exact mul_le_mul h hWη (norm_nonneg _) (by norm_num)
  have hF : ‖F‖ ≤ (152 / 400 + 1 / 6) * b * e := by
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ (1 / (k : ℝ)) * ((152 / 100 / 4 + 1 / 6) * (b * (1 - t))) :=
        mul_le_mul (betaD_sub_one_bound ht ht₁ hk₀) hCenter (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [e]; ring
  have hIm :
      (A + (t : ℂ) * (B + E) + (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im =
        (A + (t : ℂ) * (B + E) + F).im := by
    have hReal : ((t : ℂ) * d * (d - 1) * (1 / 2 : ℂ)).im = 0 := by
      dsimp only [d]
      have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hh, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ofReal_im]
    rw [show (t : ℂ) * d * (d - 1) * (J L * conj (W L)) =
      F + (t : ℂ) * d * (d - 1) * (1 / 2 : ℂ) by dsimp only [F]; ring,
      ← add_assoc, add_im, hReal, add_zero]
  change _ = Neg.neg (A + (t : ℂ) * (B + E) +
    (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u at hExact
  rw [hExact, hIm, abs_div, abs_neg, abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  have hProd : ‖(t : ℂ) * (B + E)‖ ≤ ‖B‖ + ‖E‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht₁.le).trans (norm_add_le _ _)
  have hAB : ‖A + (t : ℂ) * (B + E)‖ ≤ ‖A‖ + (‖B‖ + ‖E‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl hProd)
  have hBound := (abs_im_le_norm (A + (t : ℂ) * (B + E) + F)).trans
    ((norm_add_le _ _).trans (add_le_add hAB le_rfl))
  change _ ≤ (53 / 10) * e * Real.sin u
  dsimp only [b] at hA hB hE hF
  linarith only [hBound, hA, hB, hE, hF, he,
    mul_le_mul_of_nonneg_left hs' (show 0 ≤ (53 / 10) * e by positivity)]

private theorem angle_le_of_three_quarters_le_cos {u : ℝ} (huπ : u ≤ Real.pi)
    (hc : 3 / 4 ≤ Real.cos u) : u ≤ 73 / 100 := by
  by_contra! h
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) huπ h
  have hlim := cos_le_quartic (x := 73 / 100) (by norm_num)
  linarith

private theorem normalizedBetaOscillatoryAtZero_lt_of_cos_ge {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 115 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hc : -(3 / 4) ≤ Real.cos u) :
    normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  let n : ℝ := (k : ℝ) + 2
  have hkR : (115 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 117 ≤ n := by dsimp [n]; linarith
  have hn₀ : 0 < n := by linarith
  have hn₃ : (117 : ℝ)^3 ≤ n^3 := by gcongr
  by_cases hleft : 3 / 4 ≤ Real.cos u
  · have hshort := angle_le_of_three_quarters_le_cos huπ.le hleft
    apply sub_pos.mp
    rcases le_total u (2 / (n + t)) with h | h
    · refine (mul_pos (sq_pos_of_pos hu) ?_).trans_le
        (first_short_arc_gain ht ht₁ hk hu h)
      have h1 : (7 / 50 : ℝ) ≤ (29 / 1000) * n - 13 / 4 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hn₀.le
      have h3 : (5 : ℝ) / n ^ 3 ≤ 5 / 117 ^ 3 := by gcongr
      nlinarith only [hn, h2, h3]
    · refine lt_of_lt_of_le ?_
        (second_short_arc_gain ht ht₁ hk h hshort)
      have h1 : (12 : ℝ) / n ≤ 12 / 117 := by gcongr
      have h2 : (5 / 2 : ℝ) / n ^ 3 ≤ (5 / 2) / 117 ^ 3 := by gcongr
      linarith
  · have h := middle_arc_gain ht ht₁ hk hu huπ
      (abs_le.mpr ⟨hc, le_of_not_ge hleft⟩)
    linarith only [h]

private theorem smooth_gain_of_error_bound {t x b c D : ℝ} {k : ℕ}
    (ht : 0 < t) (ht₁ : t < 1) (hk : 115 ≤ k) (hx : -1 < x)
    (hb : 0 ≤ b) (hbudget : c ≤ 115 * ((116 / 117) * b - 10033 / 13455000))
    (hcoef : 0 ≤ (116 / 117) * b - 10033 / 13455000)
    (hsec : b * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (hD : |D| ≤ c * ((1 - t) / (k : ℝ)) * (x + 1)) :
    (10033 / 13455000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) + D := by
  have hξ : 0 < x + 1 := by linarith
  have hδ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  have hkR : (115 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hd : (116 / 117 : ℝ) ≤ betaD t k := by
    refine le_trans ?_ (beta_normalizer_bounds t ht ht₁ k).1.le
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hs := (le_div_iff₀ hξ).mp hsec
  have hmain : (116 / 117) * (b * (1 - t) * (x + 1)) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) :=
    mul_le_mul hd hs (by positivity) (by linarith)
  have hc : c / (k : ℝ) ≤ (116 / 117) * b - 10033 / 13455000 := by
    apply (div_le_iff₀ hk₀).mpr
    rw [mul_comm]
    exact hbudget.trans (mul_le_mul_of_nonneg_right hkR hcoef)
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hξ.le
  have herr' : c * ((1 - t) / (k : ℝ)) * (x + 1) ≤
      ((116 / 117) * b - 10033 / 13455000) * (1 - t) * (x + 1) := by
    simpa only [div_mul_eq_mul_div, mul_div_assoc, mul_right_comm c] using herr
  have h := (abs_le.mp (hD.trans herr')).1
  linear_combination hmain + h

private theorem normalizedBetaSmoothCorrelation_sub_endpoint_ge {t u : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 115 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (10033 / 13455000) * (1 - t) * (1 - Real.cos u) ≤
      normalizedBetaSmoothCorrelation t k u -
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) := by
  let x := -Real.cos u
  let e := (1 - t) / (k : ℝ)
  let Δ := normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x
  let Δ₀ := normalizedBetaSmoothErrorAtZero t k
  have hx : -1 < x := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl huπ.le hu
    rw [Real.cos_zero] at h
    exact neg_lt_neg h
  have hx' : x < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hu.le le_rfl huπ
    rw [Real.cos_pi] at h
    linarith [show x = -Real.cos u from rfl]
  have hξ : x + 1 = 1 - Real.cos u := by dsimp [x]; ring
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hsec := (limitingCorrelationIntegral_secant_explicit ht ht₁ hx hx').1
  have hz : |Δ₀| ≤ (94 / 100) * e := (smooth_error_endpoint_bound ht ht₁ hk).le
  have hmargin : (10033 / 13455000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) +
        (Δ - Δ₀) := by
    by_cases hleft : x ≤ -(3 / 4)
    · have hsmall := angle_le_of_three_quarters_le_cos huπ.le (by dsimp [x] at hleft; linarith)
      apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 19 / 240) (c := 41 / 5)
        (by norm_num) (by norm_num) (by norm_num) hsec
      rw [hξ]
      exact smooth_error_sub_endpoint_bound ht ht₁ hk hu hsmall
    · have hleft' : -(3 / 4) ≤ x := (le_of_not_ge hleft)
      by_cases hneg : x ≤ 0
      · obtain ⟨hC₁, hC₂⟩ :=
          smooth_error_real_arc_bounds ht ht₁ hk hu huπ hleft' hneg
        by_cases hhalf : x ≤ -(1 / 2)
        · have hξ₀ : 1 / 4 ≤ x + 1 := by linarith
          have hD := (abs_sub Δ Δ₀).trans (add_le_add (hC₁ hhalf).le hz)
          have hsec' := limiting_secant_reflection_with_correction ht ht₁ hx hx'
          have hb : (1699 / 20000 : ℝ) ≤ 19 / 240 + (3 * (x + 1) / 4) *
              (118129 / 2025000 - 8761331 / 318937500) := by linarith only [hξ₀]
          apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 1699 / 20000) (c := 48 / 5)
            (by norm_num) (by norm_num) (by norm_num)
            ((mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht₁.le)).trans hsec')
          calc
            _ ≤ (12 / 5) * e := by linarith
            _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x + 1 - 1 / 4 by linarith)]
        · have hξ₀ : 1 / 2 ≤ x + 1 := by linarith
          have hD := (abs_sub Δ Δ₀).trans (add_le_add (hC₂ (le_of_not_ge hhalf)).le hz)
          apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 19 / 240) (c := 548 / 100)
            (by norm_num) (by norm_num) (by norm_num) hsec
          calc
            _ ≤ (274 / 100) * e := by linarith
            _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x + 1 - 1 / 2 by linarith)]
      · have hc : |Real.cos u| ≤ 3 / 4 := abs_le.mpr ⟨hcos, by dsimp [x] at hneg; linarith⟩
        have hD := (abs_sub Δ Δ₀).trans
          (add_le_add (abs_smooth_error_le_of_nonneg_x ht ht₁ hk hu huπ hc) hz)
        apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 19 / 240) (c := 624 / 100)
          (by norm_num) (by norm_num) (by norm_num) hsec
        calc
          _ ≤ (624 / 100) * e := by linarith
          _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x by exact le_of_not_ge hneg)]
  rw [← hξ]
  dsimp only [Δ, Δ₀] at hmargin
  linarith only [hmargin]

private theorem Q_div_eq_smooth_add_oscillatory {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : Odd k) (hu : 0 < u) (huπ : u < Real.pi) :
    (Q (1 + t) (k + 2)).eval (-Real.cos u) /
      (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
        normalizedBetaSmoothCorrelation t k u / betaRho t k + normalizedBetaOscillatory t k u := by
  have h := Q_div_eq_normalizedBetaCorrelation t ht ht₁ k hk hu huπ
  have hosc := normalizedBetaOscillatory_eq (t := t) (k := k) hu huπ
  dsimp only at h hosc
  rw [h, hosc]
  unfold normalizedBetaSmoothCorrelation
  ring

private theorem Q_div_at_endpoint_eq {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 115 ≤ k) (hkOdd : Odd k) :
    (Q (1 + t) (k + 2)).eval (-1) / (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
      (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) /
        betaRho t k + normalizedBetaOscillatoryAtZero t k := by
  let A := normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k
  have hright : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsGT_le_nhdsNE 0
  have hArc : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 Real.pi := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds Real.pi_pos)] with u hu huπ
    exact ⟨hu, huπ⟩
  have hL := ((tendsto_analyticLimitingCorrelation_endpoint t ht ht₁).mono_left hright).congr'
    (f₂ := fun u : ℝ => limitingCorrelationIntegral t (-Real.cos u)) (by
      filter_upwards [hArc] with u hu
      rw [analyticLimitingCorrelation_eq_integral t ht ht₁ (θ := Real.pi - u)
        (by simpa only [Real.sin_pi_sub] using (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'),
        Real.cos_pi_sub])
  have hΔ := (tendsto_normalizedBetaSmoothError_endpoint ht ht₁ (show 0 < k by omega)).mono_left
    hright
  have hC := ((hL.const_mul (betaD t k)).add hΔ).congr'
    (f₂ := normalizedBetaSmoothCorrelation t k) (Filter.Eventually.of_forall fun u => by ring)
  have hO := (oscillatory_endpoint_limit ht ht₁ hk).mono_left hright
  have hNormalized := ((hC.div_const (betaRho t k)).add hO).congr'
    (f₂ := fun u : ℝ => (Q (1 + t) (k + 2)).eval (-Real.cos u) / A) (by
      filter_upwards [hArc] with u hu
      exact (Q_div_eq_smooth_add_oscillatory ht ht₁ hkOdd hu.1 hu.2).symm)
  have hCont : Continuous (fun u : ℝ => (Q (1 + t) (k + 2)).eval (-Real.cos u) / A) :=
    ((Q (1 + t) (k + 2)).continuous.comp Real.continuous_cos.neg).div_const _
  have hEval := (hCont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simpa only [A, Real.cos_zero] using tendsto_nhds_unique hEval hNormalized

/-- For odd degree at least 117, the endpoint gap has a quantitative lower bound
on `[-1, 3/4]`, positive away from the left endpoint. -/
theorem endpoint_minimum_left_middle_of_odd_degree_ge_117 {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 115 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) ∧
      normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (10033 / 13455000) ≤
        (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) := by
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨le_rfl, fun h => (lt_irrefl _ h).elim, by simp⟩
  let u := Real.arccos (-x)
  have hcos : Real.cos u = -x :=
    Real.cos_arccos (by linarith) (by linarith)
  have hu : 0 < u := Real.arccos_pos.mpr (by linarith)
  have huπ : u < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos' : -(3 / 4) ≤ Real.cos u := by rw [hcos]; linarith
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2.1
  have hA : 0 < normalizer (1 + t) (k + 2) := by
    unfold normalizer
    push_cast
    rw [show 1 + t + ((k : ℝ) + 2) - 1 = t + k + 2 by ring]
    positivity
  let scale := normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hC := normalizedBetaSmoothCorrelation_sub_endpoint_ge ht ht₁ hk hu huπ hcos'
  rw [hcos, sub_neg_eq_add, add_comm 1 x] at hC
  have hO := normalizedBetaOscillatoryAtZero_lt_of_cos_ge ht ht₁ hk hu huπ hcos'
  have hNormalized : ((10033 / 13455000) * (1 - t) * (x + 1)) / betaRho t k ≤
      ((Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1)) / scale := by
    have hEval := Q_div_eq_smooth_add_oscillatory ht ht₁ hkOdd hu huπ
    rw [hcos, neg_neg] at hEval
    dsimp only [scale]
    rw [sub_div, hEval, Q_div_at_endpoint_eq ht ht₁ hk hkOdd]
    have hSmooth := div_le_div_of_nonneg_right hC hρ.le
    rw [sub_div] at hSmooth
    linarith only [hSmooth, hO]
  have hGap : normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (10033 / 13455000) ≤
      (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) := calc
    _ = ((10033 / 13455000) * (1 - t) * (x + 1)) / betaRho t k * scale := by
      dsimp only [scale]
      field_simp [hρ.ne'] <;> ring
    _ ≤ _ := (le_div_iff₀ hScale).mp hNormalized
  have hξ : 0 < x + 1 := by linarith
  have hStrict := sub_pos.mp ((by positivity : 0 <
    normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (10033 / 13455000)).trans_le hGap)
  exact ⟨hStrict.le, fun _ => hStrict, hGap⟩

/-- For odd degree at least `131`, the Dencil polynomial correlation has its
strict minimum at the left endpoint throughout `[-1, 3/4]`. -/
theorem endpoint_minimum_left_middle_of_large_odd_degree {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) := by
  obtain ⟨hle, hlt, _⟩ := endpoint_minimum_left_middle_of_odd_degree_ge_117 ht ht₁
    (by omega : 115 ≤ k) hkOdd hx hx'
  exact ⟨hle, hlt⟩

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
