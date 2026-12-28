/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology
   mirror-E: none(waiver:exact-cfmp-original-gram-radial-threshold)
   anchors: []
   utility: none
   digest: Strict translated-cosh quartic ordering and genuine finite critical-radius classification beyond prior local contraction. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPRadialTopology
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

def pairDiscriminant (A B C : ℝ) : ℝ :=
  2 * (A*B + A*C + B*C) - A^2 - B^2 - C^2

def cubic (a b c d e f : ℝ) : ℝ :=
  (b*e+c*f-a*d)*(a+d) + (a*d+c*f-b*e)*(b+e)
    + (a*d+b*e-c*f)*(c+f) + a*b*f+a*c*e+b*c*d+d*e*f

def adjacentSum (a b c d e f : ℝ) : ℝ :=
  a*b+a*c+a*e+a*f+b*c+b*d+b*f+c*d+c*e+d*e+d*f+e*f

def radialPolynomial (a b c d e f t : ℝ) : ℝ :=
  16+8*(a+b+c+d+e+f)*t+4*adjacentSum a b c d e f*t^2
    +2*cubic a b c d e f*t^3+pairDiscriminant (a*d) (b*e) (c*f)*t^4

private theorem radial_det (a b c d e f t : ℝ) :
    -(gram (1+t*a) (1+t*b) (1+t*c) (1+t*d) (1+t*e) (1+t*f)).det =
      radialPolynomial a b c d e f t := by
  norm_num [radialPolynomial, adjacentSum, cubic, pairDiscriminant, gram,
    Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk,
    Fin.castSucc, Fin.castAdd, Fin.succ, Fin.val_zero, Fin.val_succ,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.castLE, Fin.cast]
  ring

-- Existing GramDomainContraction proves local contraction and contains its
-- private quartic coefficients. The private expansion above gives this module
-- access to those expressions; the following strict threshold laws are new.
def thresholdPolynomial (A B C D t : ℝ) : ℝ :=
  16 + A*t + B*t^2 + C*t^3 + D*t^4

theorem scaled_quartic_strict (A B C D u v : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : D < 0)
    (hu : 0 < u) (huv : u < v) :
    u^3 * thresholdPolynomial A B C D v <
      v^3 * thresholdPolynomial A B C D u := by
  have hv : 0 < v := hu.trans huv
  have hdiff : 0 < v-u := sub_pos.mpr huv
  have h3 : 0 < v^3-u^3 := by
    have h := mul_pos hdiff (show 0 < v^2+v*u+u^2 by positivity)
    nlinarith only [h]
  have h2 : 0 ≤ v^2-u^2 := by
    have h := mul_nonneg hdiff.le (show 0 ≤ v+u by positivity)
    nlinarith only [h]
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg hA hu.le) hv.le) h2
  have hB' := mul_nonneg (show 0 ≤ B*u^2*v^2 by positivity) hdiff.le
  have hnegD : 0 < -D := neg_pos.mpr hD
  have hD' := mul_nonneg (show 0 ≤ (-D)*u^3*v^3 by positivity) hdiff.le
  unfold thresholdPolynomial
  nlinarith only [h3,h1,hB',hD']

theorem quartic_negative_at_large_radius (A B C D : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : D < 0) :
    ∃ v > 0, thresholdPolynomial A B C D v < 0 := by
  let W := 16+A+B+|C|
  let v := 1+W/(-D)
  have hW : 0 < W := by dsimp [W]; positivity
  have hD' : 0 < -D := neg_pos.mpr hD
  have hv1 : 1 ≤ v := by dsimp [v]; linarith [div_pos hW hD']
  have hv : 0 < v := by linarith
  have hv2 : v ≤ v^2 := by
    nlinarith only [mul_nonneg hv.le (sub_nonneg.mpr hv1)]
  have hv3 : v^2 ≤ v^3 := by
    nlinarith only [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv1)]
  have hc1 := mul_nonneg hA (sub_nonneg.mpr (hv2.trans hv3))
  have hc2 := mul_nonneg hB (sub_nonneg.mpr hv3)
  have hc3 := mul_nonneg (sub_nonneg.mpr (le_abs_self C)) (show 0 ≤ v^3 by positivity)
  have hWv : W+D*v=D := by
    dsimp [v]
    field_simp [ne_of_lt hD]
    ring
  have hprod := mul_neg_of_neg_of_pos hD (show 0 < v^3 by positivity)
  have hbound : thresholdPolynomial A B C D v ≤ v^3*(W+D*v) := by
    unfold thresholdPolynomial
    dsimp [W]
    nlinarith only [hc1,hc2,hc3,hv1.trans (hv2.trans hv3)]
  refine ⟨v,hv,?_⟩
  rw [hWv] at hbound
  nlinarith only [hbound,hprod]

theorem quartic_unique_positive_threshold (A B C D : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : D < 0) :
    ∃! r : ℝ, 0 < r ∧ thresholdPolynomial A B C D r = 0 := by
  obtain ⟨v,hv,hneg⟩ := quartic_negative_at_large_radius A B C D hA hB hD
  have hzero : thresholdPolynomial A B C D 0 = 16 := by
    unfold thresholdPolynomial; ring
  have hcont : Continuous (thresholdPolynomial A B C D) := by unfold thresholdPolynomial; fun_prop
  have hm : (0:ℝ) ∈ Set.Icc (thresholdPolynomial A B C D v) (thresholdPolynomial A B C D 0) := by
    rw [hzero]; exact ⟨hneg.le,by norm_num⟩
  obtain ⟨r,hr,hroot⟩ := intermediate_value_Icc' hv.le hcont.continuousOn hm
  have hrpos : 0 < r := by
    by_contra! hn
    have he : r=0 := le_antisymm hn hr.1
    rw [he,hzero] at hroot
    norm_num at hroot
  refine ⟨r,⟨hrpos,hroot⟩,?_⟩
  intro y hy
  rcases lt_trichotomy y r with h | h | h
  · have hs := scaled_quartic_strict A B C D y r hA hB hD hy.1 h
    rw [hy.2,hroot] at hs
    simp at hs
  · exact h
  · have hs := scaled_quartic_strict A B C D r y hA hB hD hrpos h
    rw [hy.2,hroot] at hs
    simp at hs

theorem quartic_sign_around_threshold (A B C D r t : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : D < 0)
    (hr : 0 < r) (hroot : thresholdPolynomial A B C D r = 0) (ht : 0 < t) :
    (0 < thresholdPolynomial A B C D t ↔ t < r) ∧
    (thresholdPolynomial A B C D t < 0 ↔ r < t) := by
  have hb : t < r → 0 < thresholdPolynomial A B C D t := by
    intro h
    have hs := scaled_quartic_strict A B C D t r hA hB hD ht h
    rw [hroot,mul_zero] at hs
    exact pos_of_mul_pos_right hs (show 0 ≤ r^3 by positivity)
  have ha : r < t → thresholdPolynomial A B C D t < 0 := by
    intro h
    have hs := scaled_quartic_strict A B C D r t hA hB hD hr h
    rw [hroot,mul_zero] at hs
    exact neg_of_mul_neg_right hs (show 0 ≤ r^3 by positivity)
  constructor
  · constructor
    · intro hp
      by_contra! h
      rcases lt_or_eq_of_le h with h|h
      · linarith [ha h]
      · rw [← h,hroot] at hp
        linarith
    · exact hb
  · constructor
    · intro hp
      by_contra! h
      rcases lt_or_eq_of_le h with h|h
      · linarith [hb h]
      · rw [h,hroot] at hp
        linarith
    · exact ha

theorem actual_negative_discriminant_threshold (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hD : pairDiscriminant (a*d) (b*e) (c*f) < 0) :
    ∃! r : ℝ, 0 < r ∧
      (gram (1+r*a) (1+r*b) (1+r*c) (1+r*d) (1+r*e) (1+r*f)).det = 0 := by
  have hA : 0 ≤ 8*(a+b+c+d+e+f) := by positivity
  have hB : 0 ≤ 4*adjacentSum a b c d e f := by unfold adjacentSum; positivity
  have hp := quartic_unique_positive_threshold _ _ (2*cubic a b c d e f) _ hA hB hD
  have heq (r : ℝ) : thresholdPolynomial (8*(a+b+c+d+e+f)) (4*adjacentSum a b c d e f)
      (2*cubic a b c d e f) (pairDiscriminant (a*d) (b*e) (c*f)) r =
      -(gram (1+r*a) (1+r*b) (1+r*c) (1+r*d) (1+r*e) (1+r*f)).det := by
    rw [radial_det]; rfl
  simp only [heq,neg_eq_zero] at hp
  exact hp

theorem actual_sign_around_threshold (a b c d e f r t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hD : pairDiscriminant (a*d) (b*e) (c*f) < 0)
    (hr : 0 < r)
    (hroot : (gram (1+r*a) (1+r*b) (1+r*c) (1+r*d) (1+r*e) (1+r*f)).det = 0)
    (ht : 0 < t) :
    ((gram (1+t*a) (1+t*b) (1+t*c) (1+t*d) (1+t*e) (1+t*f)).det < 0 ↔ t < r) ∧
    (0 < (gram (1+t*a) (1+t*b) (1+t*c) (1+t*d) (1+t*e) (1+t*f)).det ↔ r < t) := by
  have hA : 0 ≤ 8*(a+b+c+d+e+f) := by positivity
  have hB : 0 ≤ 4*adjacentSum a b c d e f := by unfold adjacentSum; positivity
  have heq (u : ℝ) : thresholdPolynomial (8*(a+b+c+d+e+f)) (4*adjacentSum a b c d e f)
      (2*cubic a b c d e f) (pairDiscriminant (a*d) (b*e) (c*f)) u =
      -(gram (1+u*a) (1+u*b) (1+u*c) (1+u*d) (1+u*e) (1+u*f)).det := by
    rw [radial_det]; rfl
  have hh : thresholdPolynomial (8*(a+b+c+d+e+f)) (4*adjacentSum a b c d e f)
      (2*cubic a b c d e f) (pairDiscriminant (a*d) (b*e) (c*f)) r = 0 := by
    rw [heq,hroot,neg_zero]
  have hs := quartic_sign_around_threshold _ _ _ _ r t hA hB hD hr hh ht
  simpa only [heq,neg_pos,neg_lt_zero] using hs

#print axioms scaled_quartic_strict
#print axioms quartic_negative_at_large_radius
#print axioms quartic_unique_positive_threshold
#print axioms quartic_sign_around_threshold
#print axioms actual_negative_discriminant_threshold
#print axioms actual_sign_around_threshold
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPRadialTopology
