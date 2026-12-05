/- GID: D5/S3/Analytic/SmolicParameterRange
   generality: G
   mirror-B: D5/B/S3/Analytic/SmolicParameterRange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Deriv, mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds]
   utility: none
   digest: A positive-area parameter range with exact zeros for Smolić's auxiliary function. -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! A sufficient parameter rectangle for the scalar auxiliary inequality in
Smolić's spectral-measure formulation of quantum speed limits. -/

set_option autoImplicit false

noncomputable section

open Real Set

namespace D5.S3.Analytic.SmolicParameterRange

/-- Smolić's two-parameter auxiliary function on the nonnegative half-line. -/
def eta (p q x : ℝ) : ℝ :=
  cos x - 1 + 2 * (x / π) ^ p + (2 * p / π) * (x / π) ^ q * sin x

private def ratio (p q x : ℝ) : ℝ :=
  ((x / π) ^ p + (p / π) * (x / π) ^ q * sin x) / (1 - cos x)

private lemma denominator_pos {x : ℝ} (hx : 0 < x) (hx' : x < 2 * π) :
    0 < 1 - cos x := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by linarith)
    (show x / 2 < π by linarith)
  have h := sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith [sq_pos_of_pos hs]

private lemma half_angle_ratio {x : ℝ} (hx : 0 < x) (hx' : x < 2 * π) :
    x * sin x / (1 - cos x) = x / sin (x / 2) * cos (x / 2) := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by linarith)
    (show x / 2 < π by linarith)
  have hcos := sin_sq_eq_half_sub (x / 2)
  have hsin := sin_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hcos hsin
  rw [hsin]
  have he : 1 - cos x = 2 * sin (x / 2) ^ 2 := by linarith
  rw [he]
  field_simp [hs.ne']

private lemma half_angle_lower {x : ℝ} (hx : 0 < x) (hx' : x < π) :
    2 * (1 - x / π) ≤ x * sin x / (1 - cos x) := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by linarith)
    (show x / 2 < π by linarith)
  have hr : 2 ≤ x / sin (x / 2) := by
    apply (le_div_iff₀ hs).2
    linarith [sin_le (show 0 ≤ x / 2 by positivity)]
  have hc : 1 - x / π ≤ cos (x / 2) := by
    convert one_sub_mul_le_cos (show 0 ≤ x / 2 by positivity)
      (show x / 2 ≤ π / 2 by linarith) using 1
    ring
  have hc0 : 0 ≤ cos (x / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  rw [half_angle_ratio hx (by linarith [pi_pos])]
  exact (mul_le_mul_of_nonneg_left hc (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hr hc0)

private lemma half_angle_upper {x : ℝ} (hx : π < x) (hx' : x < 2 * π) :
    x * sin x / (1 - cos x) ≤ 2 * (1 - x / π) := by
  have hx0 : 0 < x := pi_pos.trans hx
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by positivity)
    (show x / 2 < π by linarith)
  have hr : 2 ≤ x / sin (x / 2) := by
    apply (le_div_iff₀ hs).2
    linarith [sin_le_one (x / 2), pi_gt_three]
  have hs' := mul_le_sin (x := (x - π) / 2) (by linarith) (by linarith)
  rw [show (x - π) / 2 = x / 2 - π / 2 by ring, sin_sub_pi_div_two] at hs'
  have hc : cos (x / 2) ≤ 1 - x / π := by
    calc
      cos (x / 2) ≤ -(2 / π * (x / 2 - π / 2)) := by linarith
      _ = 1 - x / π := by field_simp; ring
  have hc0 : cos (x / 2) ≤ 0 :=
    hc.trans (sub_nonpos.mpr ((le_div_iff₀ pi_pos).2 (by simpa using hx.le)))
  rw [half_angle_ratio hx0 hx']
  exact (mul_le_mul_of_nonpos_right hr hc0).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

private lemma ratio_deriv (p q : ℝ) {x : ℝ} (hx : 0 < x) (hn : 0 < 1 - cos x) :
    HasDerivAt (ratio p q)
      ((x / π) ^ p / (x * (1 - cos x)) *
        (p * (1 - (x / π) ^ (1 + q - p) * (1 - q * sin x / x)) -
          x * sin x / (1 - cos x))) x := by
  have hy : 0 < x / π := div_pos hx pi_pos
  have hrpow (r : ℝ) : HasDerivAt (fun t : ℝ => (t / π) ^ r)
      (r * (x / π) ^ r / x) x := by
    have h := (hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')).comp x
      ((hasDerivAt_id x).div_const π)
    have he : r * (x / π) ^ (r - 1) * (1 / π) = r * (x / π) ^ r / x := by
      rw [rpow_sub_one hy.ne']
      field_simp [hx.ne', pi_ne_zero]
    exact he ▸ h
  have hnum := (hrpow p).add (((hrpow q).const_mul (p / π)).mul (hasDerivAt_sin x))
  have hden := (hasDerivAt_cos x).const_sub 1
  have h := hnum.div hden hn.ne'
  convert h using 1
  · rfl
  dsimp
  have hpower : (x / π) ^ p * (x / π) ^ (1 + q - p) = (x / π) ^ q * (x / π) := by
    rw [← rpow_add hy, show p + (1 + q - p) = q + 1 by ring, rpow_add_one hy.ne']
  have hscaled : π * ((x / π) ^ p * (x / π) ^ (1 + q - p)) = x * (x / π) ^ q := by
    rw [hpower]
    field_simp [pi_ne_zero]
  have htrig : sin x ^ 2 = (1 - cos x) * (1 + cos x) := by
    nlinarith [sin_sq_add_cos_sq x]
  field_simp [hx.ne', pi_ne_zero, hn.ne']
  linear_combination
    -(p * (1 - cos x) * (x - q * sin x)) * hscaled +
    (p * x ^ 2 * (x / π) ^ q) * htrig

private lemma sin_le_pi_sub {x : ℝ} (hx : x ≤ π) : sin x ≤ π - x := by
  simpa only [sin_pi_sub] using sin_le (sub_nonneg.mpr hx)

private lemma neg_sin_le_sub_pi {x : ℝ} (hx : π ≤ x) : -sin x ≤ x - π := by
  simpa only [sin_sub_pi] using sin_le (sub_nonneg.mpr hx)

private lemma ratio_bracket {p q x : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hq' : q < 1) (ha : 1 + q - p ≤ 1) (hx : 0 < x) :
    let b := p * ((x / π) ^ (1 + q - p) * (1 - q * sin x / x) - 1)
    (x ≤ π → p * (1 + q) * (x / π - 1) ≤ b) ∧
    (π ≤ x → b ≤ p * (1 + q) * (x / π - 1)) := by
  dsimp only
  have hy := div_pos hx pi_pos
  have hf : 0 ≤ 1 - q * sin x / x := by
    rw [sub_nonneg, div_le_iff₀ hx, one_mul]
    exact (mul_le_mul_of_nonneg_left (sin_le hx.le) hq).trans
      (mul_le_of_le_one_left hx.le hq'.le)
  have he : x / π * (1 - q * sin x / x) - 1 = x / π - 1 - q * (sin x / π) := by
    field_simp [pi_ne_zero, hx.ne']
    ring
  constructor
  · intro hx'
    have hy₁ : x / π ≤ 1 := (div_le_iff₀ pi_pos).2 (by simpa using hx')
    have hr : x / π ≤ (x / π) ^ (1 + q - p) := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hy hy₁ ha
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hs : sin x / π ≤ 1 - x / π := by
      rw [← div_self pi_ne_zero, ← sub_div]
      exact div_le_div_of_nonneg_right (sin_le_pi_sub hx') pi_pos.le
    calc
      _ ≤ x / π - 1 - q * (sin x / π) := by
        nlinarith only [mul_le_mul_of_nonneg_left hs hq]
      _ = _ := he.symm
      _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_right hr hf) 1
  · intro hx'
    have hy₁ : 1 ≤ x / π := (le_div_iff₀ pi_pos).2 (by simpa using hx')
    have hr : (x / π) ^ (1 + q - p) ≤ x / π := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hy₁ ha
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hs : -(sin x / π) ≤ x / π - 1 := by
      rw [← neg_div, ← div_self pi_ne_zero, ← sub_div]
      exact div_le_div_of_nonneg_right (neg_sin_le_sub_pi hx') pi_pos.le
    calc
      _ ≤ x / π * (1 - q * sin x / x) - 1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right hr hf) 1
      _ = _ := he
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs hq]

private lemma first_period_pos {p q x : ℝ} (hp : p ∈ Icc (3 / 4 : ℝ) (3 / 2))
    (hq : q ∈ Icc (0 : ℝ) (1 / 4)) (hx : 0 < x) (hx' : x < 2 * π) (hne : x ≠ π) :
    0 < eta p q x := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hq1 : q < 1 := by linarith [hq.2]
  have ha : 1 + q - p ≤ 1 := by linarith [hp.1, hq.2]
  have hb : p * (1 + q) < 2 :=
    (mul_le_mul hp.2 (show 1 + q ≤ 5 / 4 by linarith [hq.2])
      (by linarith [hq.1]) (by norm_num)).trans_lt (by norm_num)
  have hc : ContinuousOn (ratio p q) (Ioo 0 (2 * π)) := by
    intro t ht
    exact (ratio_deriv p q ht.1 (denominator_pos ht.1 ht.2)).continuousAt.continuousWithinAt
  have hmin : ratio p q π < ratio p q x := by
    rcases lt_or_gt_of_ne hne with hl | hr
    · have hanti : StrictAntiOn (ratio p q) (Ioc 0 π) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioc ..)
          (hc.mono (fun t ht => ⟨ht.1, by linarith [ht.2, pi_pos]⟩)) ?_
        rw [interior_Ioc]
        intro t ht
        have ht' : t < 2 * π := by linarith [ht.2, pi_pos]
        have hn := denominator_pos ht.1 ht'
        rw [(ratio_deriv p q ht.1 hn).deriv]
        apply mul_neg_of_pos_of_neg (div_pos (rpow_pos_of_pos (div_pos ht.1 pi_pos) _)
          (mul_pos ht.1 hn))
        have hh := half_angle_lower ht.1 ht.2
        have hb' := (ratio_bracket hp0 hq.1 hq1 ha ht.1).1 ht.2.le
        have ht₁ : t / π - 1 < 0 := sub_neg.mpr ((div_lt_iff₀ pi_pos).2 (by simpa using ht.2))
        nlinarith only [hh, hb', mul_pos_of_neg_of_neg (sub_neg.mpr hb) ht₁]
      exact hanti ⟨hx, hl.le⟩ ⟨pi_pos, le_rfl⟩ hl
    · have hmono : StrictMonoOn (ratio p q) (Ico π (2 * π)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ico ..)
          (hc.mono (fun t ht => ⟨pi_pos.trans_le ht.1, ht.2⟩)) ?_
        rw [interior_Ico]
        intro t ht
        have ht0 := pi_pos.trans ht.1
        have hn := denominator_pos ht0 ht.2
        rw [(ratio_deriv p q ht0 hn).deriv]
        apply mul_pos (div_pos (rpow_pos_of_pos (div_pos ht0 pi_pos) _) (mul_pos ht0 hn))
        have hh := half_angle_upper ht.1 ht.2
        have hb' := (ratio_bracket hp0 hq.1 hq1 ha ht0).2 ht.1.le
        have ht₁ : 0 < t / π - 1 := sub_pos.mpr ((lt_div_iff₀ pi_pos).2 (by simpa using ht.1))
        nlinarith only [hh, hb', mul_pos (sub_pos.mpr hb) ht₁]
      exact hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hr.le, hx'⟩ hr
  have hpi : ratio p q π = 1 / 2 := by norm_num [ratio, pi_ne_zero]
  rw [hpi, ratio, lt_div_iff₀ (denominator_pos hx hx')] at hmin
  unfold eta
  rw [mul_div_assoc]
  nlinarith only [hmin]

private lemma tail_pos {p q x : ℝ} (hp : p ∈ Icc (3 / 4 : ℝ) (3 / 2))
    (hq : q ∈ Icc (0 : ℝ) (1 / 4)) (hx : 2 * π ≤ x) :
    0 < eta p q x := by
  let y := x / π
  have hy : 2 ≤ y := (le_div_iff₀ pi_pos).2 hx
  have hy0 : 0 < y := by linarith
  have hp0 : 0 < p := by linarith [hp.1]
  rcases lt_or_ge x (3 * π) with hx' | hx'
  · have hsin : 0 ≤ sin x := by
      rw [show x = (x - 2 * π) + 2 * π by ring, sin_add_two_pi]
      exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hpow : 1 < y ^ p := Real.one_lt_rpow (by linarith) hp0
    have hterm : 0 ≤ (2 * p / π) * y ^ q * sin x := by positivity
    unfold eta
    change 0 < cos x - 1 + 2 * y ^ p + (2 * p / π) * y ^ q * sin x
    linarith only [neg_one_le_cos x, hpow, hterm]
  have hy3 : 3 ≤ y := (le_div_iff₀ pi_pos).2 (by simpa using hx')
  have hy1 : 1 ≤ y := by linarith
  have hqpow : 1 ≤ y ^ q := Real.one_le_rpow hy1 hq.1
  have hpq : (1 / 2 : ℝ) ≤ p - q := by linarith [hp.1, hq.2]
  have hsqrt : (3 / 2 : ℝ) < y ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow]
    apply (lt_sqrt (by norm_num)).2
    linarith only [hy3]
  have hpow := hsqrt.trans_le (rpow_le_rpow_of_exponent_le hy1 hpq)
  have hcoeff : p / π < 1 / 2 := by
    apply (div_lt_iff₀ pi_pos).2
    linarith [hp.2, pi_gt_three]
  have hsin : -(p / π) ≤ (p / π) * sin x := by
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (neg_one_le_sin x)
      (div_nonneg hp0.le pi_pos.le)
  have hfactor : 1 < y ^ (p - q) + (p / π) * sin x := by linarith
  have hprod : 1 < y ^ q * (y ^ (p - q) + (p / π) * sin x) :=
    (one_mul (y ^ (p - q) + (p / π) * sin x) ▸ hfactor).trans_le
      (mul_le_mul_of_nonneg_right hqpow (by linarith))
  have he : y ^ q * y ^ (p - q) = y ^ p := by
    rw [← rpow_add hy0, show q + (p - q) = p by ring]
  rw [mul_add, he] at hprod
  unfold eta
  change 0 < cos x - 1 + 2 * y ^ p + (2 * p / π) * y ^ q * sin x
  rw [mul_div_assoc]
  nlinarith only [hprod, neg_one_le_cos x]

/-- On the closed rectangle `[3/4,3/2] × [0,1/4]`, the auxiliary function is
nonnegative on the half-line and vanishes precisely at zero and π. -/
theorem nonneg_and_zero_iff {p q x : ℝ} (hp : p ∈ Icc (3 / 4 : ℝ) (3 / 2))
    (hq : q ∈ Icc (0 : ℝ) (1 / 4)) (hx : 0 ≤ x) :
    0 ≤ eta p q x ∧ (eta p q x = 0 ↔ x = 0 ∨ x = π) := by
  have hp0 : 0 < p := by linarith [hp.1]
  by_cases hzero : x = 0
  · subst x
    simp [eta, zero_rpow hp0.ne']
  by_cases hpi : x = π
  · subst x
    have hval : eta p q π = 0 := by norm_num [eta, pi_ne_zero]
    simp [hval]
  have hpos : 0 < eta p q x := by
    rcases lt_or_ge x (2 * π) with h | h
    · exact first_period_pos hp hq (lt_of_le_of_ne hx (Ne.symm hzero)) h hpi
    · exact tail_pos hp hq h
  simp [hpos.le, hpos.ne', hzero, hpi]

end D5.S3.Analytic.SmolicParameterRange
