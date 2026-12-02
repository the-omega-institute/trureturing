/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact tent response of a normalized positive-part ramp. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent

/-- The response retains the positive part of the smaller of two affine expressions. -/
def rampTent (p q y x : ℝ) : ℝ := max (min (p * x - q * y) (p * y - q * x)) 0

/-- Weighted midpoint excess of one positive-part ramp. -/
def excess (p q x y : ℝ) : ℝ :=
  max (p * x - q * y) 0 + max (q * x - p * y) 0 - (p + q) * max (x - y) 0

private theorem positive_part_sub (b : ℝ) : max b 0 - b = max (-b) 0 := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb, max_eq_right (neg_nonpos.mpr hb), sub_self]
  · rw [max_eq_right hb, max_eq_left (neg_nonneg.mpr hb), zero_sub]

private theorem right_requires_first {p q x y : ℝ} (hxy : y ≤ x)
    (h : excess p q x y = rampTent p q y x) : 0 ≤ p * x - q * y := by
  let a := p * x - q * y
  let b := q * x - p * y
  have hsum : a + b = (p + q) * (x - y) := by dsimp [a, b]; ring
  have hdiff : max a 0 + max b 0 - (a + b) = max a 0 - a + (max b 0 - b) := by ring
  unfold excess rampTent at h
  rw [max_eq_left (sub_nonneg.mpr hxy), ← hsum] at h
  rw [show p * y - q * x = -b by dsimp [b]; ring] at h
  change max a 0 + max b 0 - (a + b) = max (min a (-b)) 0 at h
  rw [hdiff, positive_part_sub b] at h
  have hle : max (min a (-b)) 0 ≤ max (-b) 0 := max_le_max (min_le_right _ _) le_rfl
  exact (le_max_right a 0).trans (by linarith)

private theorem left_requires_second {p q x y : ℝ} (hxy : x ≤ y)
    (h : excess p q x y = rampTent p q y x) : q * x - p * y ≤ 0 := by
  by_contra! hb
  have hf : min (p * x - q * y) (p * y - q * x) ≤ 0 :=
    (min_le_right _ _).trans (by linarith)
  unfold excess rampTent at h
  rw [max_eq_right (sub_nonpos.mpr hxy), mul_zero, sub_zero,
    max_eq_left hb.le, max_eq_right hf] at h
  linarith [le_max_right (p * x - q * y) 0]

private theorem exact_domain (p q y : ℝ) :
    (∀ x : ℝ, excess p q x y = rampTent p q y x) ↔
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ (p - q) * y := by
  constructor
  · intro hall
    let c := (p - q) * y
    have hc : 0 ≤ c := by
      have hh := right_requires_first (le_refl y) (hall y)
      dsimp [c]
      linarith only [hh]
    have hpos : 0 < c + 1 := by linarith
    refine ⟨?_, ?_, hc⟩
    · by_contra! hp
      let d := (c + 1) / (-p)
      have hd : 0 ≤ d := (div_pos hpos (neg_pos.mpr hp)).le
      have hd_mul : d * (-p) = c + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hp.ne)
      have hh := right_requires_first (show y ≤ y + d by linarith) (hall (y + d))
      nlinarith only [hh, hd_mul, show c = (p - q) * y by rfl]
    · by_contra! hq
      let d := (c + 1) / (-q)
      have hd : 0 ≤ d := (div_pos hpos (neg_pos.mpr hq)).le
      have hd_mul : d * (-q) = c + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hq.ne)
      have hh := left_requires_second (show y - d ≤ y by linarith) (hall (y - d))
      nlinarith only [hh, hd_mul, show c = (p - q) * y by rfl]
  · rintro ⟨hp, hq, hc⟩ x
    unfold excess rampTent
    rcases le_total y x with hxy | hxy
    · have hd := sub_nonneg.mpr hxy
      have ha : 0 ≤ p * x - q * y := by nlinarith only [mul_nonneg hp hd, hc]
      have hmin : p * y - q * x ≤ p * x - q * y := by
        nlinarith only [mul_nonneg (add_nonneg hp hq) hd]
      rw [max_eq_left ha, max_eq_left hd, min_eq_right hmin]
      rcases le_total 0 (q * x - p * y) with hb | hb
      · rw [max_eq_left hb, max_eq_right (show p * y - q * x ≤ 0 by linarith)]
        ring
      · rw [max_eq_right hb, max_eq_left (show 0 ≤ p * y - q * x by linarith)]
        ring
    · have hd := sub_nonneg.mpr hxy
      have hb : q * x - p * y ≤ 0 := by nlinarith only [mul_nonneg hq hd, hc]
      have hmin : p * x - q * y ≤ p * y - q * x := by
        nlinarith only [mul_nonneg (add_nonneg hp hq) hd]
      simp only [max_eq_right hb, max_eq_right (sub_nonpos.mpr hxy), min_eq_left hmin,
        add_zero, mul_zero, sub_zero]


private theorem positive_part_defect (a b : ℝ) :
    max a 0 + max (-b) 0 = max (a-b) 0 + max (min a b) 0 + max (-max a b) 0 := by
  rcases le_total a b with hab | hba <;>
    rcases le_total a 0 with ha | ha <;>
    rcases le_total b 0 with hb | hb <;>
    simp_all <;> linarith

private theorem product_defect (s z : ℝ) :
    max (s*z) 0 - s*max z 0 = max (-s) 0 * |z| := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 z with hz | hz
  · rw [max_eq_left (mul_nonneg hs hz), max_eq_left hz,
      max_eq_right (neg_nonpos.mpr hs), zero_mul, sub_self]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs hz), max_eq_right hz,
      max_eq_right (neg_nonpos.mpr hs), mul_zero, zero_mul, sub_zero]
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs hz), max_eq_left hz,
      max_eq_left (neg_nonneg.mpr hs), abs_of_nonneg hz]
    ring
  · rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos hs hz), max_eq_right hz,
      max_eq_left (neg_nonneg.mpr hs), abs_of_nonpos hz]
    ring

/-- For arbitrary real parameters the pointwise excess is the tent plus two explicit
nonnegative corrections. Both corrections vanish for every observation if and only if
the two slopes and the common affine value at the center are nonnegative. -/
theorem ramp_midpoint_excess_and_uniform_domain (p q y x : ℝ) :
    (excess p q x y = rampTent p q y x +
      max (-max (p*x-q*y) (p*y-q*x)) 0 + max (-(p+q)) 0 * |x-y|) ∧
    ((∀ z : ℝ, excess p q z y = rampTent p q y z) ↔
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ (p-q)*y) := by
  refine ⟨?_, exact_domain p q y⟩
  unfold excess rampTent
  have a := positive_part_defect (p*x-q*y) (p*y-q*x)
  rw [show -(p*y-q*x) = q*x-p*y by ring,
    show p*x-q*y-(p*y-q*x) = (p+q)*(x-y) by ring] at a
  linarith only [a, product_defect (p+q) (x-y)]

end D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent
