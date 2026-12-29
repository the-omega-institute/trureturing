/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification
   mirror-E: none(waiver:exact-cfmp-mixed-angular-gram-and-vertex-gauge)
   anchors: []
   utility: none
   digest: Original angular Gram cofactors, strict mixed ideal boundary numerator and determinant signs, and exact local face gauge limit synchronization. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPVertexGaugeCompactification
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

def angularGram (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gram f e d a b c

def angleNumerator (a b c d e f : ℝ) : ℝ := N a b d f e c

theorem inverse_numerator_factor (a b c d e f : ℝ) :
    angleNumerator a b c d e f =
      (b+a*c)*(d+a*e)+(1-a^2)*(c*e+f) := by
  unfold angleNumerator N
  ring

theorem angular_offdiag_cofactor (a b c d e f : ℝ) :
    (angularGram a b c d e f).adjugate 0 1 = angleNumerator a b c d e f := by
  rw [Matrix.adjugate_apply]
  norm_num [angularGram, gram, angleNumerator, N, Matrix.updateRow_apply, Pi.single_apply,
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

theorem angular_diagonal_cofactor (a b c d e f : ℝ) :
    (angularGram a b c d e f).adjugate 0 0 = -(D1 a b c) := by
  rw [Matrix.adjugate_apply]
  norm_num [angularGram, gram, D1, Matrix.updateRow_apply, Pi.single_apply,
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

theorem inverse_numerator_positive (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h1 : a+b+c ≤ Real.pi) (h2 : a+d+e ≤ Real.pi)
    (h3 : c+e+f ≤ Real.pi) :
    0 < angleNumerator (Real.cos a) (Real.cos b) (Real.cos c)
      (Real.cos d) (Real.cos e) (Real.cos f) := by
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsc := Real.sin_pos_of_pos_of_lt_pi hc (by linarith)
  have hse := Real.sin_pos_of_pos_of_lt_pi he (by linarith)
  have hbnd : Real.sin a * Real.sin c ≤ Real.cos b + Real.cos a * Real.cos c := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi hb.le
      (show Real.pi-(a+c) ≤ Real.pi by linarith) (show b ≤ Real.pi-(a+c) by linarith)
    rw [Real.cos_pi_sub, Real.cos_add] at hh
    linarith
  have dbnd : Real.sin a * Real.sin e ≤ Real.cos d + Real.cos a * Real.cos e := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi hd.le
      (show Real.pi-(a+e) ≤ Real.pi by linarith) (show d ≤ Real.pi-(a+e) by linarith)
    rw [Real.cos_pi_sub, Real.cos_add] at hh
    linarith
  have habs : |c-e| < Real.pi-f := by
    rw [abs_lt]
    constructor <;> linarith
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (c-e))
    (show Real.pi-f ≤ Real.pi by linarith) habs
  rw [Real.cos_abs, Real.cos_pi_sub, Real.cos_sub] at hcos
  have hpos : 0 < Real.cos c*Real.cos e + Real.sin c*Real.sin e + Real.cos f := by
    linarith
  have hprod := mul_le_mul hbnd dbnd (mul_nonneg hsa.le hse.le)
    ((mul_nonneg hsa.le hsc.le).trans hbnd)
  have hs : 0 < (Real.sin a)^2 := by positivity
  have hprod2 := mul_pos hs hpos
  rw [inverse_numerator_factor,← Real.sin_sq]
  nlinarith only [hprod,hprod2]

theorem angular_offdiag_positive (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h1 : a+b+c ≤ Real.pi) (h2 : a+d+e ≤ Real.pi)
    (h3 : c+e+f ≤ Real.pi) :
    0 < (angularGram (Real.cos a) (Real.cos b) (Real.cos c)
      (Real.cos d) (Real.cos e) (Real.cos f)).adjugate 0 1 := by
  rw [angular_offdiag_cofactor]
  exact inverse_numerator_positive a b c d e f ha hb hc hd he hf h1 h2 h3

theorem face_additive_recover (x y z p q r : ℝ)
    (hxy : x+y=p) (hxz : x+z=q) (hyz : y+z=r) :
    x=(p+q-r)/2 ∧ y=(p+r-q)/2 ∧ z=(q+r-p)/2 := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem face_additive_sync (x y z a b c : ℝ)
    (hxy : x+y=a+b) (hxz : x+z=a+c) (hyz : y+z=b+c) :
    x=a ∧ y=b ∧ z=c := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem face_positive_product_sync (x y z a b c : ℝ)
    (hx : 0 < x) (_hy : 0 < y) (_hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hxy : x*y=a*b) (hxz : x*z=a*c) (hyz : y*z=b*c) :
    x=a ∧ y=b ∧ z=c := by
  have heq : x^2*(b*c)=a^2*(b*c) := by
    calc
      _ = x^2*(y*z) := by rw [hyz]
      _ = (x*y)*(x*z) := by ring
      _ = (a*b)*(a*c) := by rw [hxy,hxz]
      _ = _ := by ring
  have hsq := mul_right_cancel₀ (ne_of_gt (mul_pos hb hc)) heq
  have hex : x=a := by
    rcases lt_trichotomy x a with h|h|h
    · have hprod := mul_pos (sub_pos.mpr h) (add_pos ha hx)
      nlinarith only [hsq,hprod]
    · exact h
    · have hprod := mul_pos (sub_pos.mpr h) (add_pos hx ha)
      nlinarith only [hsq,hprod]
  subst x
  exact ⟨rfl,mul_left_cancel₀ (ne_of_gt ha) hxy,mul_left_cancel₀ (ne_of_gt ha) hxz⟩

open Filter
open scoped Topology
theorem face_additive_tendsto {ι : Type} (l : Filter ι) (x y z : ι → ℝ) (p q r : ℝ)
    (hxy : Tendsto (fun t => x t+y t) l (𝓝 p))
    (hxz : Tendsto (fun t => x t+z t) l (𝓝 q))
    (hyz : Tendsto (fun t => y t+z t) l (𝓝 r)) :
    Tendsto x l (𝓝 ((p+q-r)/2)) ∧ Tendsto y l (𝓝 ((p+r-q)/2)) ∧
      Tendsto z l (𝓝 ((q+r-p)/2)) := by
  constructor
  · have h := ((hxy.add hxz).sub hyz).div_const 2
    convert h using 1
    funext t
    ring
  constructor
  · have h := ((hxy.add hyz).sub hxz).div_const 2
    convert h using 1
    funext t
    ring
  · have h := ((hxz.add hyz).sub hxy).div_const 2
    convert h using 1
    funext t
    ring

theorem angular_selected_jacobi (a b c d e f : ℝ) :
    D1 a b c * D1 a d e - angleNumerator a b c d e f ^ 2 =
      (1-a^2)*(angularGram a b c d e f).det := by
  norm_num [angularGram, gram, angleNumerator, D1, N,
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

theorem angular_det_negative_of_ideal (a b c d e f : ℝ)
    (hn : 0 < angleNumerator a b c d e f)
    (ha : 0 < 1-a^2) (hi : D1 a b c = 0) :
    (angularGram a b c d e f).det < 0 := by
  have h := angular_selected_jacobi a b c d e f
  rw [hi,zero_mul,zero_sub] at h
  have hp : 0 < angleNumerator a b c d e f ^ 2 := by positivity
  have hh : (1-a^2)*(angularGram a b c d e f).det < 0 := by linarith
  exact neg_of_mul_neg_right hh ha.le

theorem mixed_positive_angle_ideal_det (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h1 : a+b+c ≤ Real.pi) (h2 : a+d+e ≤ Real.pi)
    (h3 : c+e+f ≤ Real.pi)
    (hi : D1 (Real.cos a) (Real.cos b) (Real.cos c) = 0) :
    (angularGram (Real.cos a) (Real.cos b) (Real.cos c)
      (Real.cos d) (Real.cos e) (Real.cos f)).det < 0 := by
  apply angular_det_negative_of_ideal
  · exact inverse_numerator_positive a b c d e f ha hb hc hd he hf h1 h2 h3
  · rw [← Real.sin_sq]
    have hh := Real.sin_pos_of_pos_of_lt_pi ha (show a < Real.pi by linarith)
    positivity
  · exact hi

#print axioms angular_selected_jacobi
#print axioms angular_det_negative_of_ideal
#print axioms mixed_positive_angle_ideal_det

#print axioms inverse_numerator_factor
#print axioms angular_offdiag_cofactor
#print axioms angular_diagonal_cofactor
#print axioms inverse_numerator_positive
#print axioms angular_offdiag_positive
#print axioms face_additive_recover
#print axioms face_additive_sync
#print axioms face_positive_product_sync
#print axioms face_additive_tendsto
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPVertexGaugeCompactification
