/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPAffineRayBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPAffineRayBoundary
   mirror-E: none(waiver:cfmp-affine-ray-boundary)
   anchors: []
   utility: none
   digest: Exact mixed normalized Gram affine-ray offset thresholds and singular kernel signs. -/

import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPAffineRayBoundary

/-- Mixed limit: triangle vertices 0,1,2, scalar star pivot at vertex3. -/
def mixedLimit (a b d y₀ y₁ y₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,-b,-a,-y₀;
     -b,0,-d,-y₁;
     -a,-d,0,-y₂;
     -y₀,-y₁,-y₂,1]

theorem mixed_limit_m1_det (a b d y : ℝ) :
    (mixedLimit a b d 0 0 y).det = b*(b*y^2-2*a*d) := by
  norm_num [mixedLimit, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk,
    Fin.castSucc, Fin.castLE, Fin.cast, Fin.val_zero, Nat.succ_eq_add_one, Nat.reduceAdd]
  ring

theorem mixed_limit_m2_det (a b d y₀ y₁ : ℝ) :
    (mixedLimit a b d y₀ y₁ 0).det = (y₀*d-y₁*a)^2-2*b*a*d := by
  norm_num [mixedLimit, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk,
    Fin.castSucc, Fin.castLE, Fin.cast, Fin.val_zero, Nat.succ_eq_add_one, Nat.reduceAdd]
  ring

theorem mixed_limit_m1_nonpositive_iff {a b d y : ℝ} (hb : 0 < b) :
    (mixedLimit a b d 0 0 y).det ≤ 0 ↔ b*y^2 ≤ 2*a*d := by
  rw [mixed_limit_m1_det]
  constructor
  · intro h
    by_contra! hn
    have hp := mul_pos hb (sub_pos.mpr hn)
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr h)

theorem mixed_limit_m2_nonpositive_iff (a b d y₀ y₁ : ℝ) :
    (mixedLimit a b d y₀ y₁ 0).det ≤ 0 ↔ (y₀*d-y₁*a)^2 ≤ 2*b*a*d := by
  rw [mixed_limit_m2_det]
  exact sub_nonpos

/-- Denominator-cleared singular kernel equations for exactly one equality star. -/
theorem mixed_m1_kernel_equations {a b d y : ℝ} (h : b*y^2=2*a*d) :
    (-b)*(-a)+(-a)*b=0 ∧
    (-b)*(-d)+(-d)*b=0 ∧
    (-a)*(-d)+(-d)*(-a)+(-y)*(b*y)=0 ∧
    (-y)*b+b*y=0 := by
  refine ⟨by ring, by ring, ?_, by ring⟩
  linear_combination -h

/-- Denominator-cleared singular kernel equations for exactly two equality stars. -/
theorem mixed_m2_kernel_equations {a b d y₀ y₁ : ℝ}
    (h : (y₀*d-y₁*a)^2=2*b*a*d) :
    let k₀ := 2*a*d^2
    let k₁ := -2*a^2*d
    let k₂ := -(y₀*d-y₁*a)*(y₀*d+y₁*a)
    let k₃ := 2*a*d*(y₀*d-y₁*a)
    (-b)*k₁+(-a)*k₂+(-y₀)*k₃=0 ∧
    (-b)*k₀+(-d)*k₂+(-y₁)*k₃=0 ∧
    (-a)*k₀+(-d)*k₁=0 ∧
    (-y₀)*k₀+(-y₁)*k₁+k₃=0 := by
  dsimp only
  refine ⟨?_, ?_, by ring, by ring⟩
  · linear_combination -a*h
  · linear_combination d*h

/-- Signs of the singular kernel's exact first-order coefficients, scaled positively. -/
theorem mixed_m1_kernel_positive {a b d y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hy : 0 < y) :
    (-d)*(b*y)<0 ∧ (-a)*(b*y)<0 ∧
    0 < 2*y*b^2-b*(b*y) := by
  refine ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hd) (mul_pos hb hy),
    mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (mul_pos hb hy), ?_⟩
  have h : 0 < y*b*b := mul_pos (mul_pos hy hb) hb
  nlinarith only [h]

theorem mixed_m2_kernel_positive {a b d y₀ y₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (h : (y₀*d-y₁*a)^2=2*b*a*d) :
    let k₀ := 2*a*d^2
    let k₁ := -2*a^2*d
    let k₂ := -(y₀*d-y₁*a)*(y₀*d+y₁*a)
    let k₃ := 2*a*d*(y₀*d-y₁*a)
    k₂*k₃<0 ∧
    0 < 2*y₀*k₀^2-k₀*k₃ ∧
    0 < 2*y₁*k₁^2-k₁*k₃ := by
  dsimp only
  have hp : 0 < y₀*d+y₁*a := add_pos (mul_pos hy₀ hd) (mul_pos hy₁ ha)
  have hs : 0 < (y₀*d-y₁*a)^2 := by rw [h]; positivity
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = -(2*a*d*(y₀*d-y₁*a)^2*(y₀*d+y₁*a)) := by ring
      _ < 0 := neg_neg_of_pos (by positivity)
  · calc
      0 < (2*a*d^2)*(2*a*d*(y₀*d+y₁*a)) := by positivity
      _ = _ := by ring
  · calc
      0 < (2*a^2*d)*(2*a*d*(y₀*d+y₁*a)) := by positivity
      _ = _ := by ring

theorem mixed_limit_m3_scaled_det (U V W y₀ y₁ y₂ : ℝ) :
    (mixedLimit (y₀*y₂*(W-1)) (y₀*y₁*(U-1)) (y₁*y₂*(V-1)) y₀ y₁ y₂).det =
    -(y₀*y₁*y₂)^2*(1+2*U*V*W-U^2-V^2-W^2) := by
  norm_num [mixedLimit, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk,
    Fin.castSucc, Fin.castLE, Fin.cast, Fin.val_zero, Nat.succ_eq_add_one, Nat.reduceAdd]
  ring

theorem hyperbolic_triangle_gram_factor (U V W : ℝ) :
    1+2*U*V*W-U^2-V^2-W^2 = (U^2-1)*(V^2-1)-(W-U*V)^2 := by ring

theorem mixed_m3_kernel_coefficient_positive {A B : ℝ}
    (ha : 0 < A) (hb : 0 < B) (h : A+B<1) :
    let S := A-1+B
    0 < A*(2*A-S) ∧ 0 < (-1 : ℝ)*(2*(-1)-S) ∧ 0 < B*(2*B-S) := by
  dsimp only
  refine ⟨mul_pos ha ?_, mul_pos_of_neg_of_neg (by norm_num) ?_, mul_pos hb ?_⟩
  · linarith
  · linarith
  · linarith

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPAffineRayBoundary
