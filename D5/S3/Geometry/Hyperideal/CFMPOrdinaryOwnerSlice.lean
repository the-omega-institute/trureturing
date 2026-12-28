/- GID: D5/S3/Geometry/Hyperideal/CFMPOrdinaryOwnerSlice
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/CFMPOrdinaryOwnerSlice
   mirror-E: none(waiver:exact-coordinate-slice)
   anchors: []
   utility: none
   digest: Exact one-owner Gram interval and polynomial derivative certificate. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Tactic

open scoped Matrix
set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.Hyperideal.CFMPOrdinaryOwnerSlice
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

def fiberK (o : ℝ) : ℝ := o^2-1
def fiberM (a b o c d : ℝ) : ℝ := a*d+b*c+o*(a*c+b*d)
def fiberD (a b o c d : ℝ) : ℝ := D1 o a b * D2 o d c

theorem opposite_square_identity (r a b o c d : ℝ) :
    fiberK o * (gram r a b o c d).det =
      (fiberK o*r-fiberM a b o c d)^2-fiberD a b o c d := by
  simp [fiberK,fiberM,fiberD,D1,D2,gram,Matrix.det_succ_row_zero,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove]
  ring

theorem ordinary_slice_iff (r a b o c d : ℝ)
    (ho : 1 < o) (hD : 0 < fiberD a b o c d) :
    (gram r a b o c d).det < 0 ↔
      (fiberM a b o c d-Real.sqrt (fiberD a b o c d))/fiberK o < r ∧
      r < (fiberM a b o c d+Real.sqrt (fiberD a b o c d))/fiberK o := by
  have hk : 0 < fiberK o := by
    unfold fiberK
    nlinarith [mul_pos (show 0 < o-1 by linarith) (show 0 < o+1 by linarith)]
  have hs := Real.sqrt_pos.mpr hD
  have hs2 := Real.sq_sqrt hD.le
  have hm : (gram r a b o c d).det < 0 ↔ fiberK o * (gram r a b o c d).det < 0 := by
    constructor
    · exact mul_neg_of_pos_of_neg hk
    · intro h
      rcases mul_neg_iff.mp h with h' | h'
      · exact h'.2
      · exact False.elim (not_lt_of_ge hk.le h'.1)
  rw [hm, opposite_square_identity]
  constructor
  · intro h
    constructor
    · apply (div_lt_iff₀ hk).2
      by_contra! hn
      have hp := mul_nonneg (show 0 ≤ fiberM a b o c d-Real.sqrt (fiberD a b o c d)-r*fiberK o by linarith)
          (show 0 ≤ fiberM a b o c d+Real.sqrt (fiberD a b o c d)-r*fiberK o by linarith)
      nlinarith only [hp,hs2,h]
    · apply (lt_div_iff₀ hk).2
      by_contra! hn
      have hp := mul_nonneg (show 0 ≤ r*fiberK o-fiberM a b o c d-Real.sqrt (fiberD a b o c d) by linarith)
          (show 0 ≤ r*fiberK o-fiberM a b o c d+Real.sqrt (fiberD a b o c d) by linarith)
      nlinarith only [hp,hs2,h]
  · rintro ⟨hl,hu⟩
    have hl' := (div_lt_iff₀ hk).1 hl
    have hu' := (lt_div_iff₀ hk).1 hu
    have hp := mul_pos
      (show 0 < r*fiberK o-fiberM a b o c d+Real.sqrt (fiberD a b o c d) by linarith)
      (show 0 < fiberM a b o c d+Real.sqrt (fiberD a b o c d)-r*fiberK o by linarith)
    nlinarith only [hp,hs2]

theorem ordinary_slice_convex (a b o c d r s t : ℝ)
    (ho : 1 < o) (hD : 0 < fiberD a b o c d)
    (hr : (gram r a b o c d).det < 0) (hs : (gram s a b o c d).det < 0)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (gram ((1-t)*r+t*s) a b o c d).det < 0 := by
  rw [ordinary_slice_iff _ _ _ _ _ _ ho hD] at hr hs ⊢
  rcases le_total r s with hrs | hsr
  · have hlow : r ≤ (1-t)*r+t*s := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hrs)]
    have hhigh : (1-t)*r+t*s ≤ s := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hrs)]
    exact ⟨hr.1.trans_le hlow,hhigh.trans_lt hs.2⟩
  · have hlow : s ≤ (1-t)*r+t*s := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hsr)]
    have hhigh : (1-t)*r+t*s ≤ r := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hsr)]
    exact ⟨hs.1.trans_le hlow,hhigh.trans_lt hr.2⟩

theorem derivative_polynomial_identity (n0 n1 o q0 q1 q2 q3 t : ℝ) :
    (n0+n1*t-o*t^2)*(q1+2*q2*t+3*q3*t^2+4*t^3) -
      2*(n1-2*o*t)*(q0+q1*t+q2*t^2+q3*t^3+t^4) =
    (n0*q1-2*n1*q0)+(2*n0*q2-n1*q1+4*o*q0)*t+
      3*(n0*q3+o*q1)*t^2+(4*n0+n1*q3+2*o*q2)*t^3+
      (2*n1+o*q3)*t^4 := by ring

theorem derivative_positive_on_nonnegative_branch (p0 p1 p2 p3 p4 t : ℝ)
    (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 < p2)
    (h3 : 0 ≤ p3) (h4 : 0 ≤ p4) (ht : 0 < t) :
    0 < p0+p1*t+p2*t^2+p3*t^3+p4*t^4 := by positivity

#print axioms opposite_square_identity
#print axioms ordinary_slice_iff
#print axioms ordinary_slice_convex
#print axioms derivative_polynomial_identity
#print axioms derivative_positive_on_nonnegative_branch
end D5.S3.Geometry.Hyperideal.CFMPOrdinaryOwnerSlice
