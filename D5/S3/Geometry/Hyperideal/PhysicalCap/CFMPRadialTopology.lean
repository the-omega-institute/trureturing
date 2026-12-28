/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology
   mirror-E: none(waiver:exact-cfmp-original-gram-radial-topology)
   anchors: []
   utility: none
   digest: Exact actual translated-cosh Gram quartic and universal shared-owner ordinary radial preservation. -/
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

theorem radial_det (a b c d e f t : ℝ) :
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

private theorem sumLower (h p q : ℝ) (_hh : 0 < h) (hp : 0 < p) (hq : 0 < q)
    (hbound : h^2 ≤ 4*p*q) : h ≤ p+q := by
  by_contra! hn
  have hprod : 0 < (h-(p+q))*(h+(p+q)) := mul_pos (sub_pos.mpr hn) (by linarith)
  nlinarith [sq_nonneg (p-q)]

theorem cubic_nonneg (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hK : 0 ≤ pairDiscriminant (a*d) (b*e) (c*f)) :
    0 ≤ cubic a b c d e f := by
  have hA := mul_pos ha hd
  have hB := mul_pos hb he
  have hC := mul_pos hc hf
  by_cases h1 : 0 ≤ b*e+c*f-a*d
  · by_cases h2 : 0 ≤ a*d+c*f-b*e
    · by_cases h3 : 0 ≤ a*d+b*e-c*f
      · unfold cubic
        positivity
      · have hH : 0 < c*f-a*d-b*e := by linarith
        have hBnd : (c*f-a*d-b*e)^2 ≤ 4*(a*d)*(b*e) := by
          unfold pairDiscriminant at hK
          nlinarith only [hK]
        have hC1 : c*f-a*d-b*e ≤ a*e+b*d := by
          apply sumLower _ _ _ hH (mul_pos ha he) (mul_pos hb hd)
          calc
            _ ≤ 4*(a*d)*(b*e) := hBnd
            _ = 4*(a*e)*(b*d) := by ring
        have hC2 : c*f-a*d-b*e ≤ a*b+d*e := by
          apply sumLower _ _ _ hH (mul_pos ha hb) (mul_pos hd he)
          calc
            _ ≤ 4*(a*d)*(b*e) := hBnd
            _ = 4*(a*b)*(d*e) := by ring
        have hpc := mul_nonneg hc.le (sub_nonneg.mpr hC1)
        have hpf := mul_nonneg hf.le (sub_nonneg.mpr hC2)
        have hpa := mul_nonneg h1 (add_nonneg ha.le hd.le)
        have hpb := mul_nonneg h2 (add_nonneg hb.le he.le)
        unfold cubic
        nlinarith only [hpc,hpf,hpa,hpb]
    · have hH : 0 < b*e-a*d-c*f := by linarith
      have hBnd : (b*e-a*d-c*f)^2 ≤ 4*(a*d)*(c*f) := by
        unfold pairDiscriminant at hK
        nlinarith only [hK]
      have hB1 : b*e-a*d-c*f ≤ a*f+c*d := by
        apply sumLower _ _ _ hH (mul_pos ha hf) (mul_pos hc hd)
        calc
          _ ≤ 4*(a*d)*(c*f) := hBnd
          _ = 4*(a*f)*(c*d) := by ring
      have hB2 : b*e-a*d-c*f ≤ a*c+d*f := by
        apply sumLower _ _ _ hH (mul_pos ha hc) (mul_pos hd hf)
        calc
          _ ≤ 4*(a*d)*(c*f) := hBnd
          _ = 4*(a*c)*(d*f) := by ring
      have h3 : 0 ≤ a*d+b*e-c*f := by linarith
      have hpb := mul_nonneg hb.le (sub_nonneg.mpr hB1)
      have hpe := mul_nonneg he.le (sub_nonneg.mpr hB2)
      have hpa := mul_nonneg h1 (add_nonneg ha.le hd.le)
      have hpc := mul_nonneg h3 (add_nonneg hc.le hf.le)
      unfold cubic
      nlinarith only [hpb,hpe,hpa,hpc]
  · have hH : 0 < a*d-b*e-c*f := by linarith
    have hBnd : (a*d-b*e-c*f)^2 ≤ 4*(b*e)*(c*f) := by
      unfold pairDiscriminant at hK
      nlinarith only [hK]
    have hA1 : a*d-b*e-c*f ≤ b*f+c*e := by
      apply sumLower _ _ _ hH (mul_pos hb hf) (mul_pos hc he)
      calc
        _ ≤ 4*(b*e)*(c*f) := hBnd
        _ = 4*(b*f)*(c*e) := by ring
    have hA2 : a*d-b*e-c*f ≤ b*c+e*f := by
      apply sumLower _ _ _ hH (mul_pos hb hc) (mul_pos he hf)
      calc
        _ ≤ 4*(b*e)*(c*f) := hBnd
        _ = 4*(b*c)*(e*f) := by ring
    have h2 : 0 ≤ a*d+c*f-b*e := by linarith
    have h3 : 0 ≤ a*d+b*e-c*f := by linarith
    have hpa := mul_nonneg ha.le (sub_nonneg.mpr hA1)
    have hpd := mul_nonneg hd.le (sub_nonneg.mpr hA2)
    have hpb := mul_nonneg h2 (add_nonneg hb.le he.le)
    have hpc := mul_nonneg h3 (add_nonneg hc.le hf.le)
    unfold cubic
    nlinarith only [hpa,hpd,hpb,hpc]

theorem polynomial_shrink (S J Q K t : ℝ)
    (hS : 0 ≤ S) (hJ : 0 ≤ J) (ht : 0 < t) (ht1 : t ≤ 1)
    (hQK : 0 ≤ K → 0 ≤ Q)
    (h0 : 0 < 16+8*S+4*J+2*Q+K) :
    0 < 16+8*S*t+4*J*t^2+2*Q*t^3+K*t^4 := by
  have h2 : 0 ≤ t^2 := sq_nonneg t
  have h3 : 0 ≤ t^3 := by positivity
  have h4 : 0 ≤ t^4 := by positivity
  have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have ht3 : t^3 ≤ t^2 := by nlinarith [mul_nonneg h2 (sub_nonneg.mpr ht1)]
  have ht4 : t^4 ≤ t^3 := by nlinarith [mul_nonneg h3 (sub_nonneg.mpr ht1)]
  by_cases hK : 0 ≤ K
  · have hQ := hQK hK
    positivity
  · have hK' : K ≤ 0 := le_of_not_ge hK
    by_cases hQ : 0 ≤ Q
    · have hbase := mul_pos (show 0 < t^3 by positivity) h0
      have hS' := mul_nonneg hS (sub_nonneg.mpr (ht3.trans ht2))
      have hJ' := mul_nonneg hJ (sub_nonneg.mpr ht3)
      have hK'' := mul_nonneg_of_nonpos_of_nonpos hK' (sub_nonpos.mpr ht4)
      nlinarith only [hbase,hS',hJ',hK'',ht3.trans (ht2.trans ht1)]
    · have hbase := mul_pos (show 0 < t^2 by positivity) h0
      have hS' := mul_nonneg hS (sub_nonneg.mpr ht2)
      have hQ' := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hQ) (sub_nonpos.mpr ht3)
      have hK'' := mul_nonneg_of_nonpos_of_nonpos hK' (sub_nonpos.mpr (ht4.trans ht3))
      nlinarith only [hbase,hS',hQ',hK'',ht2.trans ht1]

theorem radial_ordinary_shrink (a b c d e f t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (h0 : (gram (1+a) (1+b) (1+c) (1+d) (1+e) (1+f)).det < 0) :
    (gram (1+t*a) (1+t*b) (1+t*c) (1+t*d) (1+t*e) (1+t*f)).det < 0 := by
  have hbase := radial_det a b c d e f 1
  simp only [one_mul] at hbase
  have hp : 0 < radialPolynomial a b c d e f 1 := by linarith
  unfold radialPolynomial at hp
  simp only [mul_one, one_pow] at hp
  have h := polynomial_shrink (a+b+c+d+e+f) (adjacentSum a b c d e f)
    (cubic a b c d e f) (pairDiscriminant (a*d) (b*e) (c*f)) t
    (by positivity) (by unfold adjacentSum; positivity) ht ht1
    (cubic_nonneg a b c d e f ha hb hc hd he hf) hp
  have hr := radial_det a b c d e f t
  unfold radialPolynomial at hr
  linarith

theorem radial_ordinary_all_scales (a b c d e f t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (ht : 0 < t) (hK : 0 ≤ pairDiscriminant (a*d) (b*e) (c*f)) :
    (gram (1+t*a) (1+t*b) (1+t*c) (1+t*d) (1+t*e) (1+t*f)).det < 0 := by
  have hQ := cubic_nonneg a b c d e f ha hb hc hd he hf hK
  have hpoly : 0 < radialPolynomial a b c d e f t := by
    unfold radialPolynomial
    have hJ : 0 ≤ adjacentSum a b c d e f := by unfold adjacentSum; positivity
    positivity
  linarith [radial_det a b c d e f t]

theorem radial_ordinary_ordered (a b c d e f u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hu : 0 < u) (huv : u ≤ v)
    (h0 : (gram (1+v*a) (1+v*b) (1+v*c) (1+v*d) (1+v*e) (1+v*f)).det < 0) :
    (gram (1+u*a) (1+u*b) (1+u*c) (1+u*d) (1+u*e) (1+u*f)).det < 0 := by
  have hv : 0 < v := hu.trans_le huv
  have heq (z : ℝ) : (u/v)*(v*z) = u*z := by field_simp
  have shr := radial_ordinary_shrink (v*a) (v*b) (v*c) (v*d) (v*e) (v*f) (u/v)
    (mul_pos hv ha) (mul_pos hv hb) (mul_pos hv hc)
    (mul_pos hv hd) (mul_pos hv he) (mul_pos hv hf)
    (div_pos hu hv) ((div_le_one hv).mpr huv) h0
  simpa only [heq] using shr

theorem shared_carrier_radial_shrink {Owner Tet : Type}
    (slot : Tet → Fin 6 → Owner) (a : Owner → ℝ) (u v : ℝ)
    (ha : ∀ e, 0 < a e) (hu : 0 < u) (huv : u ≤ v)
    (h0 : ∀ i, (gram (1+v*a (slot i 0)) (1+v*a (slot i 1))
      (1+v*a (slot i 2)) (1+v*a (slot i 3))
      (1+v*a (slot i 4)) (1+v*a (slot i 5))).det < 0) :
    ∀ i, (gram (1+u*a (slot i 0)) (1+u*a (slot i 1))
      (1+u*a (slot i 2)) (1+u*a (slot i 3))
      (1+u*a (slot i 4)) (1+u*a (slot i 5))).det < 0 := by
  intro i
  exact radial_ordinary_ordered _ _ _ _ _ _ _ _
    (ha _) (ha _) (ha _) (ha _) (ha _) (ha _) hu huv (h0 i)

#print axioms radial_ordinary_all_scales
#print axioms radial_ordinary_ordered
#print axioms shared_carrier_radial_shrink

#print axioms radial_det
#print axioms cubic_nonneg
#print axioms polynomial_shrink
#print axioms radial_ordinary_shrink
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPRadialTopology
