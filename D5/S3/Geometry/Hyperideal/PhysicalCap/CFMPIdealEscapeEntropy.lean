/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPIdealEscapeEntropy
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPIdealEscapeEntropy
   mirror-E: none(waiver:exact-cfmp-link-gram-area-entropy-identities)
   anchors: []
   utility: none
   digest: Actual hyperideal truncation link determinant, exact area polynomial identities, and ideal binary entropy log-ratio. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPIdealEscapeEntropy
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

def linkNumeratorGram (r a b o c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![r^2-1, r*a+d, r*b+c; r*a+d, a^2-1, a*b+o; r*b+c, a*b+o, b^2-1]

def triangleDefect (p q r : ℝ) : ℝ :=
  1+2*p*q*r-p^2-q^2-r^2

def scaledLinkGram (p q r x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x^2,x*y*p,x*z*q; x*y*p,y^2,y*z*r; x*z*q,y*z*r,z^2]

theorem actual_link_numerator_det (r a b o c d : ℝ) :
    (linkNumeratorGram r a b o c d).det = -(gram r a b o c d).det := by
  norm_num [linkNumeratorGram, gram,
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

theorem scaled_link_det (p q r x y z : ℝ) :
    (scaledLinkGram p q r x y z).det = (x*y*z)^2 * triangleDefect p q r := by
  simp [scaledLinkGram, triangleDefect, Matrix.det_fin_three]
  ring

theorem actual_link_defect (r a b o c d p q h x y z : ℝ)
    (hx : x^2 = r^2-1) (hy : y^2 = a^2-1) (hz : z^2 = b^2-1)
    (hp : x*y*p = r*a+d) (hq : x*z*q = r*b+c) (hh : y*z*h = a*b+o) :
    (x*y*z)^2 * triangleDefect p q h = -(gram r a b o c d).det := by
  rw [← scaled_link_det]
  have he : scaledLinkGram p q h x y z = linkNumeratorGram r a b o c d := by
    unfold scaledLinkGram linkNumeratorGram
    rw [hx,hy,hz,hp,hq,hh]
  rw [he,actual_link_numerator_det]

def angleProductDenom (p q r : ℝ) : ℝ :=
  (p^2-1)*(q^2-1)*(r^2-1)
def areaW (p q r : ℝ) : ℝ := 1+p+q+r
def areaRealNumerator (p q r : ℝ) : ℝ :=
  (p*q-r)*(p*r-q)*(q*r-p) -
    triangleDefect p q r*((p*q-r)+(p*r-q)+(q*r-p))
def areaImagCoefficient (p q r : ℝ) : ℝ :=
  (p*q-r)*(p*r-q)+(p*q-r)*(q*r-p)+(p*r-q)*(q*r-p)-triangleDefect p q r

theorem area_product_real (p q r : ℝ) :
    (areaW p q r ^ 2 + triangleDefect p q r)*areaRealNumerator p q r =
      -(angleProductDenom p q r)*(areaW p q r ^ 2-triangleDefect p q r) := by
  unfold areaW areaRealNumerator angleProductDenom triangleDefect
  ring

theorem area_product_imag (p q r : ℝ) :
    (areaW p q r ^ 2 + triangleDefect p q r)*areaImagCoefficient p q r =
      2*areaW p q r*angleProductDenom p q r := by
  unfold areaW areaImagCoefficient angleProductDenom triangleDefect
  ring

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p*Real.log p-(1-p)*Real.log (1-p)

theorem ideal_entropy_log_ratio (u v w : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (h : u = v+w) :
    Real.log (u^2)-(v/u)*Real.log (v^2)-(w/u)*Real.log (w^2) =
      2*binaryEntropy (v/u) := by
  have hx : 1-v/u=w/u := by
    field_simp [ne_of_gt hu]
    linarith
  unfold binaryEntropy
  rw [hx]
  rw [Real.log_div (ne_of_gt hv) (ne_of_gt hu),
      Real.log_div (ne_of_gt hw) (ne_of_gt hu)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  have hsum : v/u+w/u=1 := by
    rw [← add_div,← h,div_self (ne_of_gt hu)]
  have hm := congrArg (fun x : ℝ => x*Real.log u) hsum
  nlinarith only [hm]

#print axioms actual_link_numerator_det
#print axioms scaled_link_det
#print axioms actual_link_defect
#print axioms area_product_real
#print axioms area_product_imag
#print axioms ideal_entropy_log_ratio
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPIdealEscapeEntropy
