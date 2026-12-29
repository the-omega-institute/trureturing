/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay
   mirror-E: none(waiver:cfmp-true-length-ray)
   anchors: []
   utility: none
   digest: Actual Gram determinant, tied maximal and triangle-dominant true-length ray ordinariness. -/

import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPTrueLengthRay

open OriginalCosineDeterminantInterface

theorem gram_opposite_product_expansion (r a b o c d : ℝ) :
    (gram r a b o c d).det =
      1 - (r^2 + a^2 + b^2 + o^2 + c^2 + d^2) -
      2*(r*a*d + r*b*c + a*b*o + c*d*o) +
      (r*o)^2 + (a*c)^2 + (b*d)^2 -
      2*(r*o*(a*c) + r*o*(b*d) + a*c*(b*d)) := by
  norm_num [gram, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk,
    Fin.addCases, Fin.castSucc, Fin.castLT, Fin.castLE, Fin.cast, Fin.val_zero,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.cast]
  ring

theorem cosh_pair_product (u v : ℝ) :
    2 * Real.cosh u * Real.cosh v = Real.cosh (u+v) + Real.cosh (u-v) := by
  rw [Real.cosh_add, Real.cosh_sub]
  ring

private theorem one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  have h := Real.cosh_sq x
  have p := Real.cosh_pos x
  nlinarith [sq_nonneg (Real.sinh x)]

private theorem sinh_nonnegative {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private theorem cosh_mono_nonnegative {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  have he : y = x + (y-x) := by ring
  rw [he, Real.cosh_add]
  have hmul := mul_nonneg (Real.cosh_pos x).le (sub_nonneg.mpr (one_le_cosh (y-x)))
  have hsin := mul_nonneg (sinh_nonnegative hx) (sinh_nonnegative (sub_nonneg.mpr hxy))
  nlinarith

private theorem cosh_sub_sq_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.cosh (u-v)^2 ≤ Real.cosh u^2 + Real.cosh v^2 := by
  rcases le_total v u with h | h
  · have a := cosh_mono_nonnegative (sub_nonneg.mpr h) (show u-v ≤ u by linarith)
    nlinarith [Real.cosh_pos (u-v), Real.cosh_pos u, sq_nonneg (Real.cosh v),
      mul_nonneg (sub_nonneg.mpr a) (add_nonneg (Real.cosh_pos u).le (Real.cosh_pos (u-v)).le)]
  · have a := cosh_mono_nonnegative (sub_nonneg.mpr h) (show v-u ≤ v by linarith)
    have he : u-v = -(v-u) := by ring
    rw [he, Real.cosh_neg]
    nlinarith [Real.cosh_pos (v-u), Real.cosh_pos v, sq_nonneg (Real.cosh u),
      mul_nonneg (sub_nonneg.mpr a) (add_nonneg (Real.cosh_pos v).le (Real.cosh_pos (v-u)).le)]

theorem tied_opposite_product_difference_sq {u v p q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : u+v=p+q) :
    4*(Real.cosh u * Real.cosh v - Real.cosh p * Real.cosh q)^2 ≤
      Real.cosh u^2+Real.cosh v^2+Real.cosh p^2+Real.cosh q^2 := by
  have h1 := cosh_pair_product u v
  have h2 := cosh_pair_product p q
  rw [h] at h1
  have he : 2*(Real.cosh u*Real.cosh v-Real.cosh p*Real.cosh q) =
      Real.cosh (u-v)-Real.cosh (p-q) := by linarith
  have hs := congrArg (fun x : ℝ => x^2) he
  have b1 := cosh_sub_sq_bound hu hv
  have b2 := cosh_sub_sq_bound hp hq
  nlinarith [mul_nonneg (Real.cosh_pos (u-v)).le (Real.cosh_pos (p-q)).le]

theorem remaining_pair_product_le {r a b o c d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : r+o=a+c) (hm : b+d ≤ r+o) :
    Real.cosh b*Real.cosh d ≤ Real.cosh r*Real.cosh o + Real.cosh a*Real.cosh c := by
  have h1 := cosh_pair_product r o
  have h2 := cosh_pair_product a c
  have h3 := cosh_pair_product b d
  rw [← ht] at h2
  have h4 := cosh_mono_nonnegative (add_nonneg hb hd) hm
  have h5 : Real.cosh (b-d) ≤ Real.cosh (r+o) := by
    rcases le_total d b with h | h
    · exact cosh_mono_nonnegative (sub_nonneg.mpr h) (by linarith)
    · have he : b-d = -(d-b) := by ring
      rw [he, Real.cosh_neg]
      exact cosh_mono_nonnegative (sub_nonneg.mpr h) (by linarith)
  linarith [Real.cosh_pos (r-o), Real.cosh_pos (a-c)]

theorem tied_maximal_pair_ordinary {r a b o c d : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (ho : 0 ≤ o) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : r+o=a+c) (hm : b+d ≤ r+o) :
    (gram (Real.cosh r) (Real.cosh a) (Real.cosh b)
      (Real.cosh o) (Real.cosh c) (Real.cosh d)).det < 0 := by
  have hdiff := tied_opposite_product_difference_sq hr ho ha hc ht
  have hrem := remaining_pair_product_le hb hd ht hm
  rw [gram_opposite_product_expansion]
  have hprod : 0 ≤ Real.cosh b*Real.cosh d := mul_nonneg (Real.cosh_pos b).le (Real.cosh_pos d).le
  have hquart := mul_nonneg hprod (sub_nonneg.mpr hrem)
  have hquart2 := mul_nonneg hprod (add_nonneg
    (mul_nonneg (Real.cosh_pos r).le (Real.cosh_pos o).le)
    (mul_nonneg (Real.cosh_pos a).le (Real.cosh_pos c).le))
  have htri1 := mul_nonneg (mul_nonneg (Real.cosh_pos r).le (Real.cosh_pos a).le) (Real.cosh_pos d).le
  have htri2 := mul_nonneg (mul_nonneg (Real.cosh_pos r).le (Real.cosh_pos b).le) (Real.cosh_pos c).le
  have htri3 := mul_nonneg (mul_nonneg (Real.cosh_pos a).le (Real.cosh_pos b).le) (Real.cosh_pos o).le
  have htri4 := mul_nonneg (mul_nonneg (Real.cosh_pos c).le (Real.cosh_pos d).le) (Real.cosh_pos o).le
  have hb2 : 1 ≤ Real.cosh b^2 := by nlinarith [one_le_cosh b, sq_nonneg (Real.cosh b-1)]
  have hd2 : 1 ≤ Real.cosh d^2 := by nlinarith [one_le_cosh d, sq_nonneg (Real.cosh d-1)]
  nlinarith [sq_nonneg (Real.cosh r), sq_nonneg (Real.cosh o), sq_nonneg (Real.cosh a), sq_nonneg (Real.cosh c)]

theorem tied_maximal_ray_ordinary {t r a b o c d : ℝ}
    (htime : 0 ≤ t)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (ho : 0 ≤ o) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : r+o=a+c) (hm : b+d ≤ r+o) :
    (gram (Real.cosh (t*r)) (Real.cosh (t*a)) (Real.cosh (t*b))
      (Real.cosh (t*o)) (Real.cosh (t*c)) (Real.cosh (t*d))).det < 0 := by
  apply tied_maximal_pair_ordinary (mul_nonneg htime hr) (mul_nonneg htime ha)
    (mul_nonneg htime hb) (mul_nonneg htime ho) (mul_nonneg htime hc) (mul_nonneg htime hd)
  · simpa only [← mul_add] using congrArg (fun x : ℝ => t*x) ht
  · simpa only [← mul_add] using mul_le_mul_of_nonneg_left hm htime


/-- Exact three-variable cube variance numerator bound. -/
theorem cube_plane_variance_bound {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1) :
    3*(x-y)^2+(x+y-2*z)^2 ≤ 4 := by
  have h1 := mul_nonneg hx (sub_nonneg.mpr hx')
  have h2 := mul_nonneg hy (sub_nonneg.mpr hy')
  have h3 := mul_nonneg hz (sub_nonneg.mpr hz')
  have h4 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')) (sub_nonneg.mpr hz')
  have h5 := mul_nonneg (mul_nonneg hx hy) hz
  nlinarith only [h1,h2,h3,h4,h5]

def triangleSchur (z₀ z₁ z₂ y₀ y₁ y₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1-z₀^2-y₀^2, -(1+z₀*z₁+y₀*y₁), -(1+z₀*z₂+y₀*y₂);
     -(1+z₀*z₁+y₀*y₁), 1-z₁^2-y₁^2, -(1+z₁*z₂+y₁*y₂);
     -(1+z₀*z₂+y₀*y₂), -(1+z₁*z₂+y₁*y₂), 1-z₂^2-y₂^2]

def triangleNormalized (z₀ z₁ z₂ y₀ y₁ y₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1-z₀^2, -(1+z₀*z₁), -(1+z₀*z₂), -y₀;
     -(1+z₀*z₁), 1-z₁^2, -(1+z₁*z₂), -y₁;
     -(1+z₀*z₂), -(1+z₁*z₂), 1-z₂^2, -y₂;
     -y₀,-y₁,-y₂,1]

theorem triangle_schur_det_negative {z₀ z₁ z₂ y₀ y₁ y₂ : ℝ}
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hz₀' : z₀ ≤ 1) (hz₁' : z₁ ≤ 1) (hz₂' : z₂ ≤ 1)
    (hy₀' : y₀ ≤ 1) (hy₁' : y₁ ≤ 1) (hy₂' : y₂ ≤ 1) :
    (triangleSchur z₀ z₁ z₂ y₀ y₁ y₂).det < 0 := by
  let s := z₀-z₁
  let t := z₀+z₁-2*z₂
  let S := y₀-y₁
  let U := y₀+y₁-2*y₂
  let Z := z₀+z₁+z₂
  let Y := y₀+y₁+y₂
  let a := 4-s^2-S^2
  let d := 12-t^2-U^2
  let b := -(s*t+S*U)
  let c := -(s*Z+S*Y)
  let e := -(t*Z+U*Y)
  let f := -3-Z^2-Y^2
  have v1 : 3*s^2+t^2 ≤ 4 := cube_plane_variance_bound hz₀ hz₁ hz₂ hz₀' hz₁' hz₂'
  have v2 : 3*S^2+U^2 ≤ 4 := cube_plane_variance_bound hy₀ hy₁ hy₂ hy₀' hy₁' hy₂'
  have hA : 0 < a := by
    dsimp [a]
    nlinarith only [v1,v2,sq_nonneg t,sq_nonneg U]
  have hD : 16 ≤ a*d-b^2 := by
    have id : a*d-b^2=48-4*(3*(s^2+S^2)+t^2+U^2)+(s*U-S*t)^2 := by
      dsimp [a,d,b]
      ring
    rw [id]
    nlinarith only [v1,v2,sq_nonneg (s*U-S*t)]
  have hF : f < 0 := by dsimp [f]; nlinarith only [sq_nonneg Z,sq_nonneg Y]
  have hK : 0 ≤ d*c^2-2*b*c*e+a*e^2 := by
    have id : a*(d*c^2-2*b*c*e+a*e^2)=(a*e-b*c)^2+(a*d-b^2)*c^2 := by ring
    have hm := mul_nonneg (show 0 ≤ a*d-b^2 by linarith) (sq_nonneg c)
    have h : 0 ≤ a*(d*c^2-2*b*c*e+a*e^2) := by rw [id]; positivity
    exact nonneg_of_mul_nonneg_right h hA
  have hneg : f*(a*d-b^2)-(d*c^2-2*b*c*e+a*e^2) < 0 := by
    have hp : 0 < a*d-b^2 := by linarith
    have h := mul_neg_of_neg_of_pos hF hp
    linarith
  have id : 36*(triangleSchur z₀ z₁ z₂ y₀ y₁ y₂).det =
      f*(a*d-b^2)-(d*c^2-2*b*c*e+a*e^2) := by
    norm_num [triangleSchur, Matrix.det_fin_three]
    dsimp [a,b,c,d,e,f,s,t,S,U,Z,Y]
    ring
  linarith

theorem normalized_triangle_schur_identity (z₀ z₁ z₂ y₀ y₁ y₂ : ℝ) :
    (triangleNormalized z₀ z₁ z₂ y₀ y₁ y₂).det =
    (triangleSchur z₀ z₁ z₂ y₀ y₁ y₂).det := by
  norm_num [triangleNormalized, triangleSchur, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk,
    Fin.castSucc, Fin.castLE, Fin.cast, Fin.val_zero, Nat.succ_eq_add_one, Nat.reduceAdd]
  ring

theorem normalized_triangle_det_negative {z₀ z₁ z₂ y₀ y₁ y₂ : ℝ}
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hz₀' : z₀ ≤ 1) (hz₁' : z₁ ≤ 1) (hz₂' : z₂ ≤ 1)
    (hy₀' : y₀ ≤ 1) (hy₁' : y₁ ≤ 1) (hy₂' : y₂ ≤ 1) :
    (triangleNormalized z₀ z₁ z₂ y₀ y₁ y₂).det < 0 := by
  rw [normalized_triangle_schur_identity]
  exact triangle_schur_det_negative hz₀ hz₁ hz₂ hy₀ hy₁ hy₂ hz₀' hz₁' hz₂' hy₀' hy₁' hy₂'

theorem triangle_dominant_lengths_ordinary {u v w p q k : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (hpu : p ≤ u) (hqv : q ≤ v) (hkw : k ≤ w) :
    (gram (Real.cosh (u+v)) (Real.cosh (u+w)) (Real.cosh p)
      (Real.cosh k) (Real.cosh q) (Real.cosh (v+w))).det < 0 := by
  let C₀ := Real.cosh u
  let C₁ := Real.cosh v
  let C₂ := Real.cosh w
  let z₀ := Real.sinh u / C₀
  let z₁ := Real.sinh v / C₁
  let z₂ := Real.sinh w / C₂
  let y₀ := Real.cosh p / C₀
  let y₁ := Real.cosh q / C₁
  let y₂ := Real.cosh k / C₂
  have hC₀ : 0 < C₀ := Real.cosh_pos u
  have hC₁ : 0 < C₁ := Real.cosh_pos v
  have hC₂ : 0 < C₂ := Real.cosh_pos w
  have hz₀ : 0 ≤ z₀ := div_nonneg (sinh_nonnegative hu) hC₀.le
  have hz₁ : 0 ≤ z₁ := div_nonneg (sinh_nonnegative hv) hC₁.le
  have hz₂ : 0 ≤ z₂ := div_nonneg (sinh_nonnegative hw) hC₂.le
  have hy₀ : 0 ≤ y₀ := div_nonneg (Real.cosh_pos p).le hC₀.le
  have hy₁ : 0 ≤ y₁ := div_nonneg (Real.cosh_pos q).le hC₁.le
  have hy₂ : 0 ≤ y₂ := div_nonneg (Real.cosh_pos k).le hC₂.le
  have hz₀' : z₀ ≤ 1 := (div_le_iff₀ hC₀).2 (by simpa using (Real.sinh_lt_cosh u).le)
  have hz₁' : z₁ ≤ 1 := (div_le_iff₀ hC₁).2 (by simpa using (Real.sinh_lt_cosh v).le)
  have hz₂' : z₂ ≤ 1 := (div_le_iff₀ hC₂).2 (by simpa using (Real.sinh_lt_cosh w).le)
  have hy₀' : y₀ ≤ 1 := (div_le_iff₀ hC₀).2 (by simpa using cosh_mono_nonnegative hp hpu)
  have hy₁' : y₁ ≤ 1 := (div_le_iff₀ hC₁).2 (by simpa using cosh_mono_nonnegative hq hqv)
  have hy₂' : y₂ ≤ 1 := (div_le_iff₀ hC₂).2 (by simpa using cosh_mono_nonnegative hk hkw)
  have hN := normalized_triangle_det_negative hz₀ hz₁ hz₂ hy₀ hy₁ hy₂ hz₀' hz₁' hz₂' hy₀' hy₁' hy₂'
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![C₀,C₁,C₂,1]
  have hG : gram (Real.cosh (u+v)) (Real.cosh (u+w)) (Real.cosh p)
      (Real.cosh k) (Real.cosh q) (Real.cosh (v+w)) =
      D * triangleNormalized z₀ z₁ z₂ y₀ y₁ y₂ * D := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [gram, D, Matrix.diagonal_mul, Matrix.mul_diagonal, triangleNormalized,
        C₀,C₁,C₂,z₀,z₁,z₂,y₀,y₁,y₂, Real.cosh_add]
    all_goals
      field_simp [(Real.cosh_pos u).ne', (Real.cosh_pos v).ne', (Real.cosh_pos w).ne']
      try nlinarith [Real.cosh_sq u, Real.cosh_sq v, Real.cosh_sq w]
  rw [hG, Matrix.det_mul, Matrix.det_mul]
  have hDD : 0 < D.det := by
    simp [D, Matrix.det_diagonal, Fin.prod_univ_succ]
    exact mul_pos hC₀ (mul_pos hC₁ hC₂)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hDD hN) hDD

theorem triangle_dominant_ray_ordinary {t u v w p q k : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (hpu : p ≤ u) (hqv : q ≤ v) (hkw : k ≤ w) :
    (gram (Real.cosh (t*(u+v))) (Real.cosh (t*(u+w))) (Real.cosh (t*p))
      (Real.cosh (t*k)) (Real.cosh (t*q)) (Real.cosh (t*(v+w)))).det < 0 := by
  simpa only [mul_add] using
    (triangle_dominant_lengths_ordinary (mul_nonneg ht hu) (mul_nonneg ht hv) (mul_nonneg ht hw)
      (mul_nonneg ht hp) (mul_nonneg ht hq) (mul_nonneg ht hk)
      (mul_le_mul_of_nonneg_left hpu ht) (mul_le_mul_of_nonneg_left hqv ht)
      (mul_le_mul_of_nonneg_left hkw ht))

theorem triangle_dominance_ordinary {r a b o c d : ℝ}
    (hb : 0 ≤ b) (ho : 0 ≤ o) (hc : 0 ≤ c)
    (h₁ : 2*(r+o) ≤ r+a+d)
    (h₂ : 2*(a+c) ≤ r+a+d)
    (h₃ : 2*(b+d) ≤ r+a+d) :
    (gram (Real.cosh r) (Real.cosh a) (Real.cosh b)
      (Real.cosh o) (Real.cosh c) (Real.cosh d)).det < 0 := by
  let u := (r+a-d)/2
  let v := (r+d-a)/2
  let w := (a+d-r)/2
  have hpu : b ≤ u := by dsimp [u]; linarith
  have hqv : c ≤ v := by dsimp [v]; linarith
  have hkw : o ≤ w := by dsimp [w]; linarith
  have h := triangle_dominant_lengths_ordinary (hb.trans hpu) (hc.trans hqv) (ho.trans hkw)
    hb hc ho hpu hqv hkw
  have e₁ : u+v=r := by dsimp [u,v]; ring
  have e₂ : u+w=a := by dsimp [u,w]; ring
  have e₃ : v+w=d := by dsimp [v,w]; ring
  simpa only [e₁,e₂,e₃] using h

theorem triangle_dominance_ray_ordinary {t r a b o c d : ℝ}
    (ht : 0 ≤ t) (hb : 0 ≤ b) (ho : 0 ≤ o) (hc : 0 ≤ c)
    (h₁ : 2*(r+o) ≤ r+a+d)
    (h₂ : 2*(a+c) ≤ r+a+d)
    (h₃ : 2*(b+d) ≤ r+a+d) :
    (gram (Real.cosh (t*r)) (Real.cosh (t*a)) (Real.cosh (t*b))
      (Real.cosh (t*o)) (Real.cosh (t*c)) (Real.cosh (t*d))).det < 0 := by
  apply triangle_dominance_ordinary (mul_nonneg ht hb) (mul_nonneg ht ho) (mul_nonneg ht hc)
  · nlinarith only [mul_le_mul_of_nonneg_left h₁ ht]
  · nlinarith only [mul_le_mul_of_nonneg_left h₂ ht]
  · nlinarith only [mul_le_mul_of_nonneg_left h₃ ht]

#print axioms triangle_dominance_ordinary
#print axioms triangle_dominance_ray_ordinary

#print axioms triangle_dominant_lengths_ordinary
#print axioms triangle_dominant_ray_ordinary

#print axioms cube_plane_variance_bound
#print axioms triangle_schur_det_negative
#print axioms normalized_triangle_schur_identity
#print axioms normalized_triangle_det_negative

#print axioms tied_maximal_ray_ordinary
#print axioms gram_opposite_product_expansion
#print axioms cosh_pair_product
#print axioms tied_opposite_product_difference_sq
#print axioms remaining_pair_product_le
#print axioms tied_maximal_pair_ordinary

end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPTrueLengthRay
