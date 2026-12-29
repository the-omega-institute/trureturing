/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkClosure
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkClosure
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Exact opposite-pair Gram and cosine saturation with literal complete row-column carrier. -/

import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPOppositeMarkClosure
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier

theorem gram_factor (r c o : ℝ) :
    (gram r c c o c c).det = (1+r)*(1+o)*((r-1)*(o-1)-4*c^2) := by
  norm_num [gram, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail,
    Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk, Fin.castSucc, Fin.castAdd,
    Fin.succ, Fin.val_zero, Fin.val_succ, Nat.succ_eq_add_one, Nat.reduceAdd,
    Fin.castLE, Fin.cast]
  ring

theorem numerator_plus_denominator (r c o : ℝ) :
    N r c c o c c + D1 r c c = (r+1)*(4*c^2-(r-1)*(o-1)) := by
  unfold N D1
  ring

theorem negative_determinant_iff {r c o : ℝ} (hr : 1<r) (ho : 1<o) :
    (gram r c c o c c).det < 0 ↔ (r-1)*(o-1)<4*c^2 := by
  rw [gram_factor]
  have hp : 0 < (1+r)*(1+o) := mul_pos (by linarith) (by linarith)
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hp.le (sub_nonneg.mpr hn))) h
  · intro h
    exact mul_neg_of_pos_of_neg hp (sub_neg.mpr h)

theorem packet_threshold_iff {r c o : ℝ} (hr : 1<r) :
    N r c c o c c ≤ -D1 r c c ↔ 4*c^2 ≤ (r-1)*(o-1) := by
  have h := numerator_plus_denominator r c o
  constructor
  · intro hn
    have hprod : (r+1)*(4*c^2-(r-1)*(o-1)) ≤ 0 := by linarith
    by_contra! hh
    have hpos := mul_pos (show 0<r+1 by linarith) (sub_pos.mpr hh)
    linarith
  · intro hp
    have hnon := mul_nonpos_of_nonneg_of_nonpos (show 0≤r+1 by linarith)
      (sub_nonpos.mpr hp)
    linarith

noncomputable def critical (c : ℝ) : ℝ := 1+4*c^2/(c-1)

theorem critical_product {c : ℝ} (hc : 1<c) :
    (critical c-1)*(c-1)=4*c^2 := by
  unfold critical
  field_simp [show c-1 ≠ 0 by linarith]
  ring

theorem critical_gt {c : ℝ} (hc : 1<c) : c < critical c := by
  by_contra! h
  have hn := mul_le_mul_of_nonneg_right (show critical c-1 ≤ c-1 by linarith)
    (show 0≤c-1 by linarith)
  rw [critical_product hc] at hn
  nlinarith [sq_nonneg (c-1)]

theorem single_mark_boundary {c : ℝ} (hc : 1<c) :
    (gram (critical c) c c c c c).det=0 := by
  rw [gram_factor, critical_product hc]
  ring

theorem double_mark_positive {c r o : ℝ} (hc : 1<c)
    (hr : critical c ≤ r) (ho : critical c ≤ o) :
    0 < (gram r c c o c c).det := by
  have hcrit := critical_gt hc
  have hip : 0 < critical c-1 := by linarith
  have hri : 0 < r-1 := by linarith
  have hoi : 0 < o-1 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (show critical c-1 ≤ r-1 by linarith) hoi.le
  have h₂ := mul_lt_mul_of_pos_left (show c-1 < o-1 by linarith) hip
  rw [critical_product hc] at h₂
  rw [gram_factor]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem single_mark_ordinary_below {c r : ℝ} (hc : 1<c) (hr : 1<r)
    (hbelow : r<critical c) : (gram r c c c c c).det < 0 := by
  apply (negative_determinant_iff hr hc).2
  have h := mul_lt_mul_of_pos_right (show r-1 < critical c-1 by linarith)
    (show 0<c-1 by linarith)
  rw [critical_product hc] at h
  exact h

/-- Each opposite owner type occurs on the literal protected carrier. -/
theorem literal_complete_row_column (a b : Fin 3) :
    ∃ t : Cell, (labels t 0).val = a.val ∧ (labels t 3).val = b.val+5 := by
  fin_cases a <;> fin_cases b <;> decide

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPOppositeMarkClosure
