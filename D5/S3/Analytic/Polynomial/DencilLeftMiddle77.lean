/- GID: D5/S3/Analytic/Polynomial/DencilLeftMiddle77
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLeftMiddle77
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil's quantitative left and middle interval comparison for odd degrees at least 77. -/

module

public import D5.S3.Analytic.Polynomial.DencilNormalizedCorrelation
import all D5.S3.Analytic.Polynomial.DencilLeftMiddleComparison
import all D5.S3.Analytic.Polynomial.DencilOscillatoryComparison
import all D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients
import all D5.S3.Analytic.Polynomial.DencilSmoothDisk
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import all D5.S3.Analytic.Polynomial.DencilLimitingSecant

/-!
The smooth comparison combines a paired disk estimate with real-arc estimates.
The oscillatory comparison uses a separate Cauchy bound at the center of the disk.
-/

open Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

private theorem oscillatory_gain_ge_61 {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hc : -(3 / 4) ≤ Real.cos u) :
    normalizedBetaOscillatoryAtZero t k ≤ normalizedBetaOscillatory t k u := by
  let n : ℝ := (k : ℝ) + 2
  have hn : 61 ≤ n := by
    have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [n]
    linarith
  have hn₀ : 0 < n := by linarith
  have hK := (oscillatoryK_zero_bounds ht ht₁ hk).2.1
  by_cases hleft : 3 / 4 ≤ Real.cos u
  · rcases le_total u (2 / (n + t)) with h | h
    · have hGain := first_short_arc_gain ht ht₁ hk hu h (gain := 11 / 400)
        (by linarith only [hK])
      change u ^ 2 * ((11 / 400) * n ^ 2 - (8 / 5) * n - 5 / n ^ 3) ≤ _ at hGain
      have hCoef : (0 : ℝ) ≤ (11 / 400) * n ^ 2 - (8 / 5) * n - 5 / n ^ 3 := by
        have hInv : (5 : ℝ) / n ^ 3 ≤ 5 / 61 ^ 3 := by gcongr
        have hLin : (1 / 20 : ℝ) ≤ (11 / 400) * n - 8 / 5 := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right hLin hn₀.le, hn, hInv]
      exact sub_nonneg.mp ((mul_nonneg (sq_nonneg _) hCoef).trans hGain)
    · have hGain := second_short_arc_split_gain ht ht₁ hk h
        (angle_le_short_arc_of_cos_ge huπ.le hleft)
      linarith only [hGain]
  · have h := middle_arc_gain_of_budget (c := 6/100) ht ht₁ hk hu huπ
      (abs_le.mpr ⟨hc, le_of_not_ge hleft⟩)
    have h₁ : (883/100:ℝ)/n ≤ (883/100)/61 := by gcongr
    have h₂ : (10:ℝ)/n^3 ≤ 10/61^3 := by gcongr
    have h' := h (by change _ ≤ _ - _ / n - _ / n^3; linarith only [h₁,h₂])
    linarith only [h']

private theorem oscillatory_gain_ge_67 {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 65 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hc : -(3 / 4) ≤ Real.cos u) :
    normalizedBetaOscillatoryAtZero t k ≤ normalizedBetaOscillatory t k u :=
  oscillatory_gain_ge_61 ht ht₁ (by omega) hu huπ hc

private theorem smooth_gain_small_parameter {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hT : t ≤ 17/20)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (1 / 10000) * (1 - t) * (1 - Real.cos u) ≤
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
  have hx₁ : x < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hu.le le_rfl huπ
    rw [Real.cos_pi] at h
    simpa [x] using neg_lt_neg h
  have hξ : x + 1 = 1 - Real.cos u := by dsimp [x]; ring
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hZ : |Δ₀| ≤ (87 / 100) * e := (smooth_error_endpoint_bound_of_degree ht ht₁ hk).le
  have hsec := limiting_secant_reflection_with_quadratic_strong ht ht₁ hx hx₁
    (q₂ := 1) (by norm_num) (by norm_num)
  let S : ℝ → ℝ := fun ξ => 2 / 25 + (3 * ξ / 4) *
    (118129 / 2025000 - 8761331 / 318937500) + ξ ^ 2 / 2 * (16420123591 / 861131250000)
  have hSec {ξ b : ℝ} (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ x + 1) (hb : b ≤ S ξ) :
      b * (1 - t) ≤
        (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
    have hq : ξ ^ 2 ≤ (x + 1) ^ 2 := by gcongr
    have hb' : b ≤ S (x + 1) := hb.trans (by dsimp [S]; linarith only [hξ₁, hq])
    have h := mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr ht₁.le)
    dsimp [S] at h
    exact h.trans (by convert hsec using 1; ring)
  have hGain {b c : ℝ} (hb : 0 ≤ b) (hbudget : c ≤ 59 * ((60 / 61) * b - 1 / 10000))
      (hcoef : 0 ≤ (60 / 61) * b - 1 / 10000)
      (hsec' : b * (1 - t) ≤
        (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
      (hD : |Δ - Δ₀| ≤ c * e * (x + 1)) :
        (1 / 10000) * (1 - t) * (x + 1) ≤
          betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) +
            (Δ - Δ₀) :=
    smooth_gain_from_secant ht ht₁ (kMin := 59) hk (by norm_num) hx (by norm_num)
      hb (by simpa using hbudget) hcoef hsec' hD
  have hScale {B c : ℝ} (hD : |Δ - Δ₀| ≤ B * e) (hB : B ≤ c * (x + 1)) :
      |Δ - Δ₀| ≤ c * e * (x + 1) :=
    hD.trans ((mul_le_mul_of_nonneg_right hB he).trans_eq (by ring))
  have hMargin : (1 / 10000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) +
        (Δ - Δ₀) := by
    by_cases hleft : x ≤ -(5 / 8)
    · by_cases near : x ≤ -(69/100)
      · have hangle : u ≤ 81 / 100 := by
          by_contra! h
          have hm := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (81/100:ℝ)) huπ.le h
          have hc := cos_le_quartic (x := 81/100) (by norm_num)
          dsimp [x] at near
          linarith only [hm,hc,near]
        apply hGain (b := 2/25) (c := 433/100) (by norm_num) (by norm_num) (by norm_num)
          (hSec (ξ := 0) le_rfl (by linarith) (by norm_num [S]))
        rw [hξ]
        have h := smooth_error_sub_endpoint_bound_of_disk_bound ht ht₁ hk (M₀ := 7/4) (by norm_num) hu (by linarith : u ≤ 9/10)
          (p := (81/100)^2) (C := 115/100) (by norm_num) (by gcongr) (by norm_num) (by norm_num)
          (fun _ hz => norm_complexSmoothError_lt_low ht ht₁ hT hk hz)
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) he) (sub_nonneg.mpr (Real.cos_le_one u)))
      · have hangle : u ≤ 9/10 := by
          by_contra! h
          have hm := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (9/10:ℝ)) huπ.le h
          have hc := cos_le_quartic (x := 9/10) (by norm_num)
          dsimp [x] at hleft
          linarith only [hm,hc,hleft]
        apply hGain (b := 88/1000) (c := 476/100) (by norm_num) (by norm_num) (by norm_num)
          (hSec (ξ := 31/100) (by norm_num) (by linarith) (by norm_num [S]))
        rw [hξ]
        have h := smooth_error_sub_endpoint_bound_of_disk_bound ht ht₁ hk (M₀ := 7/4) (by norm_num) hu hangle
          (p := (9/10)^2) (C := 1265/1000) (by norm_num) (by gcongr) (by norm_num) (by norm_num)
          (fun _ hz => norm_complexSmoothError_lt_low ht ht₁ hT hk hz)
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) he) (sub_nonneg.mpr (Real.cos_le_one u)))
    · by_cases hhalf : x ≤ -(1/2)
      · have hsin := Real.sin_pos_of_pos_of_lt_pi hu huπ
        have hs : 78/100 < Real.sin u := by
          by_contra! h
          have h₀ : 0 ≤ Real.cos u := by dsimp [x] at hhalf; linarith
          have h₁ : Real.cos u ≤ 5/8 := by dsimp [x] at hleft; linarith
          nlinarith only [pow_le_pow_left₀ h₀ h₁ 2, pow_le_pow_left₀ hsin.le h 2,
             Real.sin_sq_add_cos_sq u]
        have hD : |Δ| ≤ (1072/1000) * e := by
          refine (abs_smooth_error_le_of_parameter_bound ht ht₁ hT hk hu huπ (a:=1/2) (by norm_num)
            (by dsimp [x] at hhalf; linarith)).trans ?_
          apply (div_le_iff₀ hsin).mpr
          norm_num
          nlinarith only [mul_le_mul_of_nonneg_left hs.le he, he]
        have hD' := (abs_sub Δ Δ₀).trans (add_le_add hD hZ)
        rw [← add_mul] at hD'
        apply hGain (b:=9/100) (c:=518/100) (by norm_num) (by norm_num) (by norm_num)
          (hSec (ξ:=3/8) (by norm_num) (by linarith) (by norm_num [S]))
        exact hScale hD' (by linarith)
      · by_cases hneg : x ≤ 0
        · have hsin := Real.sin_pos_of_pos_of_lt_pi hu huπ
          have hs : 43/50 < Real.sin u := by
            by_contra! h
            have hc₀ : 0 ≤ Real.cos u := by dsimp [x] at hneg; linarith
            have hc₁ : Real.cos u ≤ 1/2 := by dsimp [x] at hhalf; linarith
            nlinarith only [pow_le_pow_left₀ hc₀ hc₁ 2,
              pow_le_pow_left₀ hsin.le h 2, Real.sin_sq_add_cos_sq u]
          have hD : |Δ| ≤ (136/100) * e := by
            refine (abs_smooth_error_le_of_parameter_bound ht ht₁ ht₁.le hk hu huπ (a:=0)
              (by norm_num) (by dsimp [x] at hneg; linarith)).trans ?_
            apply (div_le_iff₀ hsin).mpr
            norm_num
            nlinarith only [mul_le_mul_of_nonneg_left hs.le he, he]
          have hD' := (abs_sub Δ Δ₀).trans (add_le_add hD hZ)
          rw [← add_mul] at hD'
          apply hGain (b := 9/100) (c := 446/100) (by norm_num) (by norm_num) (by norm_num)
            (hSec (ξ := 1/2) (by norm_num) (by linarith) (by norm_num [S]))
          exact hScale hD' (by linarith)
        · have hc : |Real.cos u| ≤ 3 / 4 :=
            abs_le.mpr ⟨hcos, by dsimp [x] at hneg; linarith⟩
          have hD := abs_smooth_error_le_on_middle_arc_ge_61 ht ht₁ hk hu huπ hc
          have hD' := (abs_sub Δ Δ₀).trans (add_le_add hD hZ)
          rw [← add_mul] at hD'
          apply hGain (b := 11 / 100) (c := 618 / 100) (by norm_num) (by norm_num) (by norm_num)
            (hSec (ξ := 1) zero_le_one (by linarith) (by norm_num [S]))
          exact hScale hD' (by linarith)
  rw [← hξ]
  dsimp only [Δ, Δ₀] at hMargin
  linarith only [hMargin]

private theorem smooth_gain_large_parameter {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hT : 17/20 ≤ t)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (1 / 10000) * (1 - t) * (1 - Real.cos u) ≤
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
  have hx₁ : x < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hu.le le_rfl huπ
    rw [Real.cos_pi] at h
    simpa [x] using neg_lt_neg h
  have hξ : x + 1 = 1 - Real.cos u := by dsimp [x]; ring
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hZ : |Δ₀| ≤ (87 / 100) * e := (smooth_error_endpoint_bound_of_degree ht ht₁ hk).le
  have hsec := limiting_secant_reflection_with_quadratic_large_parameter ht ht₁ hT hx hx₁
    (q₂ := 1) (by norm_num) (by norm_num)
  let S : ℝ → ℝ := fun ξ => 179 / 2000 + (3 * ξ / 4) *
    (118129 / 2025000 - 8761331 / 318937500) + ξ ^ 2 / 2 * (16420123591 / 861131250000)
  have hSec {ξ b : ℝ} (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ x + 1) (hb : b ≤ S ξ) :
      b * (1 - t) ≤
        (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
    have hq : ξ ^ 2 ≤ (x + 1) ^ 2 := by gcongr
    have hb' : b ≤ S (x + 1) := hb.trans (by dsimp [S]; linarith only [hξ₁, hq])
    have h := mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr ht₁.le)
    dsimp [S] at h
    exact h.trans (by convert hsec using 1; ring)
  have hGain {b c : ℝ} (hb : 0 ≤ b) (hbudget : c ≤ 59 * ((60 / 61) * b - 1 / 10000))
      (hcoef : 0 ≤ (60 / 61) * b - 1 / 10000)
      (hsec' : b * (1 - t) ≤
        (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
      (hD : |Δ - Δ₀| ≤ c * e * (x + 1)) :
        (1 / 10000) * (1 - t) * (x + 1) ≤
          betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) +
            (Δ - Δ₀) :=
    smooth_gain_from_secant ht ht₁ (kMin := 59) hk (by norm_num) hx (by norm_num)
      hb (by simpa using hbudget) hcoef hsec' hD
  have hScale {B c : ℝ} (hD : |Δ - Δ₀| ≤ B * e) (hB : B ≤ c * (x + 1)) :
      |Δ - Δ₀| ≤ c * e * (x + 1) :=
    hD.trans ((mul_le_mul_of_nonneg_right hB he).trans_eq (by ring))
  have hMargin : (1 / 10000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) +
        (Δ - Δ₀) := by
    by_cases hleft : x ≤ -(5 / 8)
    · by_cases near : x ≤ -(69/100)
      · have hangle : u ≤ 81 / 100 := by
          by_contra! h
          have hm := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (81/100:ℝ)) huπ.le h
          have hc := cos_le_quartic (x := 81/100) (by norm_num)
          dsimp [x] at near
          linarith only [hm,hc,near]
        apply hGain (b := 179/2000) (c := 511/100) (by norm_num) (by norm_num) (by norm_num)
          (hSec (ξ := 0) le_rfl (by linarith) (by norm_num [S]))
        rw [hξ]
        have h := smooth_error_sub_endpoint_bound_of_disk_bound ht ht₁ hk (M₀ := 413/200) (by norm_num) hu (by linarith : u ≤ 9/10)
          (p := (81/100)^2) (C := 115/100) (by norm_num) (by gcongr) (by norm_num) (by norm_num)
          (fun _ hz => norm_complexSmoothError_lt_all ht ht₁ ht₁.le hk hz)
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) he) (sub_nonneg.mpr (Real.cos_le_one u)))
      · have hangle : u ≤ 9/10 := by
          by_contra! h
          have hm := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (9/10:ℝ)) huπ.le h
          have hc := cos_le_quartic (x := 9/10) (by norm_num)
          dsimp [x] at hleft
          linarith only [hm,hc,hleft]
        apply hGain (b := 975/10000) (c := 562/100) (by norm_num) (by norm_num) (by norm_num)
          (hSec (ξ := 31/100) (by norm_num) (by linarith) (by norm_num [S]))
        rw [hξ]
        have h := smooth_error_sub_endpoint_bound_of_disk_bound ht ht₁ hk (M₀ := 413/200) (by norm_num) hu hangle
          (p := (9/10)^2) (C := 1265/1000) (by norm_num) (by gcongr) (by norm_num) (by norm_num)
          (fun _ hz => norm_complexSmoothError_lt_all ht ht₁ ht₁.le hk hz)
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) he) (sub_nonneg.mpr (Real.cos_le_one u)))
    · by_cases hhalf : x ≤ -(1/2)
      · have hsin := Real.sin_pos_of_pos_of_lt_pi hu huπ
        have hs : 78/100 < Real.sin u := by
          by_contra! h
          have h₀ : 0 ≤ Real.cos u := by dsimp [x] at hhalf; linarith
          have h₁ : Real.cos u ≤ 5/8 := by dsimp [x] at hleft; linarith
          nlinarith only [pow_le_pow_left₀ h₀ h₁ 2, pow_le_pow_left₀ hsin.le h 2,
             Real.sin_sq_add_cos_sq u]
        have hD : |Δ| ≤ (1285/1000) * e := by
          refine (abs_smooth_error_le_of_parameter_bound ht ht₁ ht₁.le hk hu huπ (a:=1/2) (by norm_num)
            (by dsimp [x] at hhalf; linarith)).trans ?_
          apply (div_le_iff₀ hsin).mpr
          norm_num
          nlinarith only [mul_le_mul_of_nonneg_left hs.le he, he]
        have hD' := (abs_sub Δ Δ₀).trans (add_le_add hD hZ)
        rw [← add_mul] at hD'
        apply hGain (b:=995/10000) (c:=23/4) (by norm_num) (by norm_num) (by norm_num)
          (hSec (ξ:=3/8) (by norm_num) (by linarith) (by norm_num [S]))
        exact hScale hD' (by linarith)
      · by_cases hneg : x ≤ 0
        · have hsin := Real.sin_pos_of_pos_of_lt_pi hu huπ
          have hs : 43/50 < Real.sin u := by
            by_contra! h
            have hc₀ : 0 ≤ Real.cos u := by dsimp [x] at hneg; linarith
            have hc₁ : Real.cos u ≤ 1/2 := by dsimp [x] at hhalf; linarith
            nlinarith only [pow_le_pow_left₀ hc₀ hc₁ 2,
              pow_le_pow_left₀ hsin.le h 2, Real.sin_sq_add_cos_sq u]
          have hD : |Δ| ≤ (136/100) * e := by
            refine (abs_smooth_error_le_of_parameter_bound ht ht₁ ht₁.le hk hu huπ (a:=0)
              (by norm_num) (by dsimp [x] at hneg; linarith)).trans ?_
            apply (div_le_iff₀ hsin).mpr
            norm_num
            nlinarith only [mul_le_mul_of_nonneg_left hs.le he, he]
          have hD' := (abs_sub Δ Δ₀).trans (add_le_add hD hZ)
          rw [← add_mul] at hD'
          apply hGain (b := 9/100) (c := 446/100) (by norm_num) (by norm_num) (by norm_num)
            (hSec (ξ := 1/2) (by norm_num) (by linarith) (by norm_num [S]))
          exact hScale hD' (by linarith)
        · have hc : |Real.cos u| ≤ 3 / 4 :=
            abs_le.mpr ⟨hcos, by dsimp [x] at hneg; linarith⟩
          have hD := abs_smooth_error_le_on_middle_arc_ge_61 ht ht₁ hk hu huπ hc
          have hD' := (abs_sub Δ Δ₀).trans (add_le_add hD hZ)
          rw [← add_mul] at hD'
          apply hGain (b := 11 / 100) (c := 618 / 100) (by norm_num) (by norm_num) (by norm_num)
            (hSec (ξ := 1) zero_le_one (by linarith) (by norm_num [S]))
          exact hScale hD' (by linarith)
  rw [← hξ]
  dsimp only [Δ, Δ₀] at hMargin
  linarith only [hMargin]

private theorem smooth_gain_ge_61 {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (1 / 10000) * (1 - t) * (1 - Real.cos u) ≤
      normalizedBetaSmoothCorrelation t k u -
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) := by
  rcases le_total t (17/20) with h | h
  · exact smooth_gain_small_parameter ht ht₁ h hk hu huπ hcos
  · exact smooth_gain_large_parameter ht ht₁ h hk hu huπ hcos

private theorem smooth_gain_ge_67 {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 65 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (1 / 10000) * (1 - t) * (1 - Real.cos u) ≤
      normalizedBetaSmoothCorrelation t k u -
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) :=
  smooth_gain_ge_61 ht ht₁ (by omega) hu huπ hcos

/-- The quantitative endpoint gap on `[-1, 3/4]` for odd degrees at least 61. -/
public theorem endpoint_minimum_left_middle_from_61
    {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) ∧
      normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (1 / 10000) ≤
        (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) := by
  exact endpoint_minimum_left_middle_of_normalized_gain ht ht₁ hx hx' (by norm_num)
    (Q_div_eq_smooth_add_oscillatory_on_arc ht ht₁ hkOdd)
    (Q_div_at_endpoint_eq_of_oscillatory_limit ht ht₁ (by omega) hkOdd
      (oscillatory_endpoint_limit_of_degree ht ht₁ hk))
    (smooth_gain_ge_61 ht ht₁ hk) (oscillatory_gain_ge_61 ht ht₁ hk)


/-- The quantitative endpoint gap on `[-1, 3/4]` for odd degrees at least 67. -/
public theorem endpoint_minimum_left_middle_from_67
    {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 65 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) ∧
      normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (1 / 10000) ≤
        (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) := by
  exact endpoint_minimum_left_middle_of_normalized_gain ht ht₁ hx hx' (by norm_num)
    (Q_div_eq_smooth_add_oscillatory_on_arc ht ht₁ hkOdd)
    (Q_div_at_endpoint_eq_of_oscillatory_limit ht ht₁ (by omega) hkOdd
      (oscillatory_endpoint_limit_of_degree ht ht₁ (by omega : 59 ≤ k)))
    (smooth_gain_ge_67 ht ht₁ hk) (oscillatory_gain_ge_67 ht ht₁ hk)

/-- Quantitative left and middle interval comparison for odd degrees at least 77. -/
public theorem endpoint_minimum_left_middle_of_odd_degree_ge_77
    {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 75 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) ∧
      normalizer (1 + t) (k + 2) ^ 2 * t * (1 - t) * (x + 1) * (1 / 10000) ≤
        (Q (1 + t) (k + 2)).eval x - (Q (1 + t) (k + 2)).eval (-1) :=
  endpoint_minimum_left_middle_from_67 ht ht₁ (by omega) hkOdd hx hx'

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
