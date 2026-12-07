/- D5 metadata:
   region: D5/S3/Geometry/Lorentz/RestCutMoment
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/RestCutMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positivity and strict radial decay of the normalized two-species rest moment. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # The two-species normalized rest moment in a gradient eigenbasis -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.RestCutMoment

noncomputable section

/-- Mass-squared entries and diagonal spatial kinetic entries. -/
structure Doublet where
  mass11 : ℝ
  mass22 : ℝ
  mass12 : ℝ
  rate1 : ℝ
  rate2 : ℝ

/-- Determinant of the radial squared-frequency matrix at squared radius t. -/
def radialDet (p : Doublet) (t : ℝ) : ℝ :=
  (p.mass11 + t * p.rate1) * (p.mass22 + t * p.rate2) - p.mass12 ^ 2

/-- The single independent entry of the mass–gradient commutator. -/
def commutatorEntry (p : Doublet) : ℝ :=
  p.mass12 * (p.rate2 - p.rate1)

/-- The squared Frobenius norm in the energy-weighted cut after removing its radial factor. -/
def normalizedMoment (p : Doublet) (t : ℝ) : ℝ :=
  2 * commutatorEntry p ^ 2 / Real.sqrt (radialDet p t)

private theorem radialDet_lt (p : Doublet) {s t : ℝ}
    (h11 : 0 < p.mass11) (h22 : 0 < p.mass22)
    (hc1 : 0 < p.rate1) (hc2 : 0 < p.rate2) (hs : 0 ≤ s) (hst : s < t) :
    radialDet p s < radialDet p t := by
  have ht : 0 ≤ t := hs.trans hst.le
  have ha : 0 < p.mass11 + s * p.rate1 := add_pos_of_pos_of_nonneg h11 (mul_nonneg hs hc1.le)
  have hd : 0 < p.mass22 + t * p.rate2 := add_pos_of_pos_of_nonneg h22 (mul_nonneg ht hc2.le)
  have hinc1 : p.mass11 + s * p.rate1 < p.mass11 + t * p.rate1 := by
    linarith only [mul_lt_mul_of_pos_right hst hc1]
  have hinc2 : p.mass22 + s * p.rate2 < p.mass22 + t * p.rate2 := by
    linarith only [mul_lt_mul_of_pos_right hst hc2]
  unfold radialDet
  exact sub_lt_sub_right
    ((mul_lt_mul_of_pos_left hinc2 ha).trans (mul_lt_mul_of_pos_right hinc1 hd)) _

/-- The invariant two-species rest moment is positive and strictly decreases as the
squared radius increases when the mass–gradient commutator is nonzero. -/
theorem strictly_decreasing_moment (p : Doublet) {s t : ℝ}
    (h11 : 0 < p.mass11) (hdet : 0 < radialDet p 0)
    (hc1 : 0 < p.rate1) (hc2 : 0 < p.rate2) (hK : commutatorEntry p ≠ 0)
    (hs : 0 ≤ s) (hst : s < t) :
    0 < normalizedMoment p t ∧ normalizedMoment p t < normalizedMoment p s := by
  have h22 : 0 < p.mass22 := by
    have hm : 0 < p.mass11 * p.mass22 := by
      simp [radialDet] at hdet
      linarith only [hdet, sq_nonneg p.mass12]
    exact pos_of_mul_pos_right hm h11.le
  have hdet_s : 0 < radialDet p s := by
    rcases hs.eq_or_lt with heq | hpos
    · rw [← heq]
      exact hdet
    · exact hdet.trans (radialDet_lt p h11 h22 hc1 hc2 (le_refl 0) hpos)
  have hgap := radialDet_lt p h11 h22 hc1 hc2 hs hst
  have hsqrt_s : 0 < Real.sqrt (radialDet p s) := Real.sqrt_pos.2 hdet_s
  have hsqrt_gap := Real.sqrt_lt_sqrt hdet_s.le hgap
  have hsqrt_t := hsqrt_s.trans hsqrt_gap
  have hnum : 0 < 2 * commutatorEntry p ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hK)
  unfold normalizedMoment
  constructor
  · exact div_pos hnum hsqrt_t
  · exact div_lt_div_of_pos_left hnum hsqrt_s hsqrt_gap

end
end D5.S3.Geometry.Lorentz.RestCutMoment
