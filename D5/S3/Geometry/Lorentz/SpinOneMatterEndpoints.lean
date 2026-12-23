/- GID: D5/S3/Geometry/Lorentz/SpinOneMatterEndpoints
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/SpinOneMatterEndpoints
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact endpoint inequalities for the spin-one mixed matter opening. -/

import D5.S3.Geometry.Lorentz.MovingMatterThreshold

/-! # Energy comparisons at total momenta eight and nine -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints

open MovingMatterThreshold (energy)

noncomputable section

private def offset (r : ℝ) : ℝ := r ^ 2 - 13 / 16

private def gap (r : ℝ) : ℝ := Real.sqrt (offset r ^ 2 + 36)

private theorem gap_ge_six (r : ℝ) : 6 ≤ gap r := by
  have h : (36 : ℝ) ≤ offset r ^ 2 + 36 := by nlinarith only [sq_nonneg (offset r)]
  have hs : Real.sqrt 36 = (6 : ℝ) := by
    convert Real.sqrt_sq (show 0 ≤ (6 : ℝ) by norm_num) using 1; norm_num
  simpa [gap, hs] using Real.sqrt_le_sqrt h

private theorem heavy_lower (r : ℝ) (hr : 1 ≤ r) (hR : r ≤ 2) :
    r / 2 + 109 / 80 ≤ energy true r := by
  have hx : 0 ≤ r / 2 + (109 : ℝ) / 80 := by linarith
  have hfactor : 0 ≤ (109 : ℝ) / 80 - (r + 2) / 4 := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hR) hfactor
  have hsq : (r / 2 + 109 / 80) ^ 2 ≤ 5 / 2 + offset r / 2 + gap r / 4 := by
    unfold offset
    nlinarith only [hprod, gap_ge_six r]
  change _ ≤ Real.sqrt (5 / 2 + offset r / 2 + gap r / 4)
  rw [← Real.sqrt_sq hx]
  exact Real.sqrt_le_sqrt hsq

private theorem light_lower (r : ℝ) (hr : 6 ≤ r) (hR : r ≤ 7) :
    r / 2 + 297 / 1000 ≤ energy false r := by
  have hx : 0 ≤ r / 2 + (297 : ℝ) / 1000 := by linarith
  have hrad : 36 ≤ r ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r + 6 by linarith)]
  have ht : 563 / 16 ≤ offset r := by
    unfold offset
    linarith only [hrad]
  have hgap : gap r ≤ offset r + 288 / 563 := by
    have hnonneg : 0 ≤ offset r + 288 / 563 := by linarith
    have hsquare : offset r ^ 2 + 36 ≤ (offset r + 288 / 563) ^ 2 := by
      nlinarith only [ht]
    unfold gap
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hsquare
  have hsq : (r / 2 + 297 / 1000) ^ 2 ≤ 5 / 2 + offset r / 2 - gap r / 4 := by
    unfold offset at hgap ⊢
    nlinarith only [hgap, hR]
  change _ ≤ Real.sqrt (5 / 2 + offset r / 2 - gap r / 4)
  rw [← Real.sqrt_sq hx]
  exact Real.sqrt_le_sqrt hsq

private theorem heavy_trial : energy true 2 < (5 : ℝ) / 2 := by
  have hsix : gap 2 < 7 := by
    unfold gap offset
    have hs := Real.sqrt_lt_sqrt (show 0 ≤ ((2 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36 by norm_num)
      (show ((2 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36 < 7 ^ 2 by norm_num)
    simpa using hs
  have hsq : 5 / 2 + offset 2 / 2 + gap 2 / 4 < ((5 : ℝ) / 2) ^ 2 := by
    norm_num [offset]
    linarith only [hsix]
  change Real.sqrt (5 / 2 + offset 2 / 2 + gap 2 / 4) < _
  exact ((Real.sqrt_lt_sqrt_iff_of_pos (show 0 < ((5 : ℝ) / 2) ^ 2 by norm_num)).2 hsq).trans_eq
    (Real.sqrt_sq (show 0 ≤ (5 : ℝ) / 2 by norm_num))

private theorem light_trial : energy false 7 < (77 : ℝ) / 20 := by
  have hgap : offset 7 ≤ gap 7 := by
    have hnonneg : 0 ≤ offset 7 := by norm_num [offset]
    calc
      offset 7 = Real.sqrt (offset 7 ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ gap 7 := Real.sqrt_le_sqrt (by linarith)
  have hsq : 5 / 2 + offset 7 / 2 - gap 7 / 4 < ((77 : ℝ) / 20) ^ 2 := by
    norm_num [offset] at hgap ⊢
    linarith only [hgap]
  change Real.sqrt (5 / 2 + offset 7 / 2 - gap 7 / 4) < _
  exact (Real.sqrt_lt_sqrt_iff_of_pos (show 0 < ((77 : ℝ) / 20) ^ 2 by norm_num)).2 hsq |>.trans_eq
    (Real.sqrt_sq (show 0 ≤ (77 : ℝ) / 20 by norm_num))

/-- At total momentum eight the mixed pair lies above the spin-one shell for
every heavy radius in the minimizing interval. The trial at nine lies below. -/
theorem endpoint_bounds :
    (∀ p : ℝ, 1 ≤ p → p ≤ 2 → Real.sqrt 32 < energy true p + energy false (8 - p)) ∧
      energy true 2 + energy false 7 < Real.sqrt (81 / 2) := by
  constructor
  · intro p hp hP
    have hH := heavy_lower p hp hP
    have hL := light_lower (8 - p) (by linarith) (by linarith)
    have hsum : (5659 : ℝ) / 1000 < energy true p + energy false (8 - p) := by
      linarith only [hH, hL]
    have hsq : Real.sqrt 32 < (5659 : ℝ) / 1000 := by
      rw [← Real.sqrt_sq (show 0 ≤ (5659 : ℝ) / 1000 by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hsq.trans hsum
  · have hsum := add_lt_add heavy_trial light_trial
    have hsq : (5 : ℝ) / 2 + 77 / 20 < Real.sqrt (81 / 2) := by
      rw [← Real.sqrt_sq (show 0 ≤ (5 : ℝ) / 2 + 77 / 20 by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hsum.trans hsq

end
end D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints
