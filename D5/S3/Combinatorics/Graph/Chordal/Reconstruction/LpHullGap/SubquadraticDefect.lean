/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticDefect
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A curvature estimate for the scalar powered distance defect. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ScalarPairCost
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Curvature of the scalar midpoint defect -/

namespace SimpleGraph.LpHullGap

open Set

private theorem symmetric_inverse_power {a t : ℝ} (ha : a < 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    2 ≤ (1 + t) ^ (a - 2) + (1 - t) ^ (a - 2) := by
  have hl : 0 < 1 + t := by linarith [ht.1]
  have hr : 0 < 1 - t := by linarith [ht.2]
  have hl' : -1 ≤ (1 + t)⁻¹ - 1 := by linarith [inv_pos.mpr hl]
  have hr' : -1 ≤ (1 - t)⁻¹ - 1 := by linarith [inv_pos.mpr hr]
  have h₁ := one_add_mul_self_le_rpow_one_add hl' (p := 2 - a) (by linarith)
  have h₂ := one_add_mul_self_le_rpow_one_add hr' (p := 2 - a) (by linarith)
  rw [show 1 + ((1 + t)⁻¹ - 1) = (1 + t)⁻¹ by ring,
    ← Real.rpow_neg_eq_inv_rpow, show -(2 - a) = a - 2 by ring] at h₁
  rw [show 1 + ((1 - t)⁻¹ - 1) = (1 - t)⁻¹ by ring,
    ← Real.rpow_neg_eq_inv_rpow, show -(2 - a) = a - 2 by ring] at h₂
  have hsum : 2 ≤ (1 + t)⁻¹ + (1 - t)⁻¹ := by
    have hsign := mul_pos hl hr
    apply (mul_le_mul_iff_left₀ hsign).mp
    field_simp [hl.ne', hr.ne']
    nlinarith only [sq_nonneg t]
  have h := mul_nonneg (show 0 ≤ 2 - a by linarith) (sub_nonneg.mpr hsum)
  nlinarith only [h₁, h₂, h]

/-- The symmetric power mean on the interval has a quadratic deficit, including
the endpoint where one of the arguments vanishes. -/
theorem symmetric_power_defect {a t : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    a * (1 - a) / 2 * t ^ 2 ≤ 1 - ((1 + t) ^ a + (1 - t) ^ a) / 2 := by
  let c := a * (1 - a)
  let f (x : ℝ) := ((1 + x) ^ a + (1 - x) ^ a) / 2 + c / 2 * x ^ 2
  let f' (x : ℝ) :=
    a / 2 * ((1 + x) ^ (a - 1) - (1 - x) ^ (a - 1)) + c * x
  let f'' (x : ℝ) :=
    a * (a - 1) / 2 * ((1 + x) ^ (a - 2) + (1 - x) ^ (a - 2)) + c
  have hderiv (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f (f' x) x := by
    have hplus := ((hasDerivAt_id x).const_add 1).rpow_const (p := a) (Or.inl (by change 1 + x ≠ 0; linarith [hx.1]))
    have hminus := ((hasDerivAt_id x).const_sub 1).rpow_const (p := a) (Or.inl (by change 1 - x ≠ 0; linarith [hx.2]))
    have hsq := ((hasDerivAt_id x).pow 2).const_mul (c / 2)
    convert ((hplus.add hminus).div_const 2).add hsq using 1
    · rfl
    · dsimp [f']
      ring
  have hderiv₂ (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f' (f'' x) x := by
    have hplus := ((hasDerivAt_id x).const_add 1).rpow_const (p := a - 1) (Or.inl (by change 1 + x ≠ 0; linarith [hx.1]))
    have hminus := ((hasDerivAt_id x).const_sub 1).rpow_const (p := a - 1) (Or.inl (by change 1 - x ≠ 0; linarith [hx.2]))
    have hlinear := (hasDerivAt_id x).const_mul c
    convert ((hplus.sub hminus).const_mul (a / 2)).add hlinear using 1
    · rfl
    · dsimp [f'']
      rw [show a - 1 - 1 = a - 2 by ring]
      ring
  have hcont : Continuous f := by
    dsimp [f]
    exact ((((Real.continuous_rpow_const ha.le).comp (continuous_const.add continuous_id)).add
      ((Real.continuous_rpow_const ha.le).comp (continuous_const.sub continuous_id))).div_const 2).add
      (continuous_const.mul (continuous_id.pow 2))
  have hconcave : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'')
      (convex_Icc (-1 : ℝ) 1) hcont.continuousOn
    · intro x hx
      exact (hderiv x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
    · intro x hx
      exact (hderiv₂ x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
    · intro x hx
      have h := symmetric_inverse_power ha₁ (by simpa only [interior_Icc] using hx)
      have hc : 0 ≤ c := mul_nonneg ha.le (sub_nonneg.mpr ha₁.le)
      have hm := mul_nonneg hc (sub_nonneg.mpr h)
      dsimp [f'', c] at hm ⊢
      nlinarith only [hm]
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heven : f (-t) = f t := by
    dsimp [f]
    rw [show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring, neg_sq, add_comm ((1 - t) ^ a)]
  have h := hconcave.2 ht ht'
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  change (1 / 2) * f t + (1 / 2) * f (-t) ≤ f ((1 / 2) * t + (1 / 2) * -t) at h
  rw [show (1 / 2 : ℝ) * t + (1 / 2) * -t = 0 by ring, heven] at h
  have hf₀ : f 0 = 1 := by norm_num [f]
  rw [hf₀] at h
  dsimp [f, c] at h
  linarith only [h]


open private signedPower pow_sub_le signedPower_product pair_product_sum from
  D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ScalarPairCost

private theorem half_power_deficit {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    (1 - a) / 2 ≤ 1 - (2 : ℝ) ^ (a - 1) := by
  have h := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) ha (sub_nonneg.mpr ha₁)
    (show a + (1 - a) = 1 by ring)
  change (2 : ℝ) ^ (a * 0 + (1 - a) * (-1)) ≤ a * 2 ^ (0 : ℝ) + (1 - a) * 2 ^ (-1 : ℝ) at h
  rw [show a * 0 + (1 - a) * (-1 : ℝ) = a - 1 by ring, Real.rpow_zero, Real.rpow_neg_one] at h
  linarith

private theorem power_from_square {a A d : ℝ} (ha : a < 1) (hA : 0 < A) (hd : 0 ≤ d) (hdA : d ≤ A) :
    A ^ (a - 1) * d ^ 2 ≤ d ^ (a + 1) := by
  rcases hd.eq_or_lt with h | h
  · subst d
    simpa using Real.rpow_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) (a + 1)
  rw [show a + 1 = a - 1 + 2 by ring, Real.rpow_add h, Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h hdA (by linarith)) (sq_nonneg _)

private theorem opposite_power_defect {a A x y : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hA : 0 < A) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxA : x ≤ A) (hyA : y ≤ A)
    (hv : 0 < x + y) :
    a * (1 - a) * (2 : ℝ) ^ (a - 2) * A ^ (a - 1) * (x - y) ^ 2 ≤
      (x + y) ^ (a + 1) - (2 : ℝ) ^ (a - 1) * ((x + y) * (x ^ a + y ^ a)) := by
  let v := x + y
  let t := (x - y) / v
  have ht : t ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · exact (le_div_iff₀ hv).mpr (by linarith)
    · exact (div_le_iff₀ hv).mpr (by linarith)
  have hm := symmetric_power_defect ha ha₁ ht
  have hxp : x = (v / 2) * (1 + t) := by
    dsimp [t]
    field_simp [show v ≠ 0 from hv.ne']
    dsimp [v]
    ring
  have hyp : y = (v / 2) * (1 - t) := by
    dsimp [t]
    field_simp [show v ≠ 0 from hv.ne']
    dsimp [v]
    ring
  have hv' : 0 < v := hv
  have hnum : (2 : ℝ) ^ (a - 1) * (v / 2) ^ a = v ^ a / 2 := by
    rw [Real.div_rpow hv'.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a).ne']
  have hR :
      (x + y) ^ (a + 1) - (2 : ℝ) ^ (a - 1) * ((x + y) * (x ^ a + y ^ a)) =
      v ^ (a + 1) * (1 - ((1 + t) ^ a + (1 - t) ^ a) / 2) := by
    change v ^ (a + 1) - (2 : ℝ) ^ (a - 1) * (v * (x ^ a + y ^ a)) = _
    rw [hxp, hyp, Real.mul_rpow (by positivity : 0 ≤ v / 2) (by linarith [ht.1]),
      Real.mul_rpow (by positivity : 0 ≤ v / 2) (by linarith [ht.2]),
      Real.rpow_add hv', Real.rpow_one]
    linarith only [show (2 : ℝ) ^ (a - 1) * (v * ((v / 2) ^ a * (1 + t) ^ a +
        (v / 2) ^ a * (1 - t) ^ a)) =
      ((2 : ℝ) ^ (a - 1) * (v / 2) ^ a) * v * ((1 + t) ^ a + (1 - t) ^ a) by ring,
      show ((2 : ℝ) ^ (a - 1) * (v / 2) ^ a) * v * ((1 + t) ^ a + (1 - t) ^ a) =
        (v ^ a / 2) * v * ((1 + t) ^ a + (1 - t) ^ a) by rw [hnum]]
  rw [hR]
  have h₁ := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hv'.le (a + 1))
  have hvA : v ≤ 2 * A := by dsimp [v]; linarith
  have hpow : (2 : ℝ) ^ (a - 1) * A ^ (a - 1) ≤ v ^ (a - 1) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hA.le]
    exact Real.rpow_le_rpow_of_nonpos hv' hvA (by linarith)
  have hmultip := mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha₁.le)) two_pos.le) (sq_nonneg (x - y)))
  have haexp : (2 : ℝ) ^ (a - 2) = 2 ^ (a - 1) / 2 := by
    rw [show a - 2 = (a - 1) - 1 by ring, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [haexp]
  refine (show a * (1 - a) * ((2 : ℝ) ^ (a - 1) / 2) * A ^ (a - 1) * (x - y) ^ 2 ≤
    v ^ (a - 1) * (a * (1 - a) / 2 * (x - y) ^ 2) by
      convert hmultip using 1 <;> ring).trans ?_
  refine h₁.trans' ?_
  dsimp [t]
  rw [show a + 1 = a - 1 + 2 by ring, Real.rpow_add hv', Real.rpow_ofNat]
  field_simp [hv'.ne']
  ring_nf
  exact le_rfl

/-- Quantitative pointwise defect for the powered distance at exponents strictly between one and two. -/
theorem signed_power_pair_defect {a A x y : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hA : 0 < A) (hxA : |x| ≤ A) (hyA : |y| ≤ A) :
    a * (1 - a) * (2 : ℝ) ^ (a - 2) * A ^ (a - 1) * (|x| - |y|) ^ 2 ≤
      |x - y| ^ (a + 1) - (2 : ℝ) ^ (a - 1) * ((x - y) * (signedPower a x - signedPower a y)) := by
  wlog hxy : x ≤ y generalizing x y
  · have h := this hyA hxA (le_of_not_ge hxy)
    rwa [abs_sub_comm y x,
      show (|y| - |x|) ^ 2 = (|x| - |y|) ^ 2 by ring,
      show (y - x) * (signedPower a y - signedPower a x) =
        (x - y) * (signedPower a x - signedPower a y) by ring] at h
  rcases lt_or_ge x 0 with hx | hx
  · rcases lt_or_ge y 0 with hy | hy
    · have hn : (x - y) * (signedPower a x - signedPower a y) ≤ (y - x) ^ (a + 1) := by
        rw [signedPower, signedPower, ite_eq_left hx, ite_eq_left hy]
        have h := pow_sub_le ha.le ha₁.le (neg_nonneg.mpr hy.le) (neg_le_neg hxy)
        rw [show -x - -y = y - x by ring] at h
        have he := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)
        rcases (sub_nonneg.mpr hxy).eq_or_lt with hzero | hpos
        · have hEq : y = x := by linarith
          subst y
          simp [Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
        · rw [Real.rpow_add hpos, Real.rpow_one]
          linarith only [he, show (x - y) * (-(-x) ^ a - -(-y) ^ a) =
            (y - x) * ((-x) ^ a - (-y) ^ a) by ring]
      rw [abs_of_neg hx, abs_of_neg hy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
        show (-x - -y) ^ 2 = (y - x) ^ 2 by ring]
      have hm := half_power_deficit ha.le ha₁.le
      have hk : a * (2 : ℝ) ^ (a - 2) ≤ 1 / 2 := by
        have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show a - 2 ≤ -1 by linarith)
        rw [Real.rpow_neg_one] at hp
        exact (mul_le_of_le_one_left (Real.rpow_nonneg (by norm_num) _) ha₁.le).trans (by simpa using hp)
      have hcoef : a * (1 - a) * (2 : ℝ) ^ (a - 2) ≤ 1 - 2 ^ (a - 1) := by
        nlinarith only [hm, mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr ha₁.le)]
      have hpow := power_from_square ha₁ hA (sub_nonneg.mpr hxy)
        (show y - x ≤ A by rw [abs_of_neg hx] at hxA; linarith)
      have hc := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha₁.le))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a - 2))
      have hmul := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a - 1))
      have hsave := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (sub_nonneg.mpr hxy) (a + 1))
      have hscale := mul_le_mul_of_nonneg_left hpow hc
      nlinarith only [hmul, hsave, hscale]
    · rw [signedPower, signedPower, ite_eq_left hx, ite_eq_right (not_lt.mpr hy),
        abs_of_neg hx, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
        show y - x = -x + y by ring,
        show (x - y) * (-(-x) ^ a - y ^ a) = (-x + y) * ((-x) ^ a + y ^ a) by ring]
      rw [abs_of_neg hx] at hxA
      rw [abs_of_nonneg hy] at hyA
      exact opposite_power_defect ha ha₁ hA (neg_nonneg.mpr hx.le) hy hxA hyA (by linarith)
  · have hy := hx.trans hxy
    have hn : (x - y) * (signedPower a x - signedPower a y) ≤ (y - x) ^ (a + 1) := by
      rw [signedPower, signedPower, ite_eq_right (not_lt.mpr hx), ite_eq_right (not_lt.mpr hy)]
      have h := pow_sub_le ha.le ha₁.le hx hxy
      have he := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)
      rcases (sub_nonneg.mpr hxy).eq_or_lt with hzero | hpos
      · have hEq : y = x := by linarith
        subst y
        simp [Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
      · rw [Real.rpow_add hpos, Real.rpow_one]
        linarith only [he, show (x - y) * (x ^ a - y ^ a) = (y - x) * (y ^ a - x ^ a) by ring]
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
      show (x - y) ^ 2 = (y - x) ^ 2 by ring]
    have hm := half_power_deficit ha.le ha₁.le
    have hk : a * (2 : ℝ) ^ (a - 2) ≤ 1 / 2 := by
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show a - 2 ≤ -1 by linarith)
      rw [Real.rpow_neg_one] at hp
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (by norm_num) _) ha₁.le).trans (by simpa using hp)
    have hcoef : a * (1 - a) * (2 : ℝ) ^ (a - 2) ≤ 1 - 2 ^ (a - 1) := by
      nlinarith only [hm, mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr ha₁.le)]
    have hpow := power_from_square ha₁ hA (sub_nonneg.mpr hxy)
      (show y - x ≤ A by rw [abs_of_nonneg hy] at hyA; linarith)
    have hc := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha₁.le))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a - 2))
    have hmul := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a - 1))
    have hsave := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (sub_nonneg.mpr hxy) (a + 1))
    have hscale := mul_le_mul_of_nonneg_left hpow hc
    nlinarith only [hmul, hsave, hscale]


/-- The powered pair-cost defect of a centered law controls variation of the absolute displacements. -/
theorem scalar_pair_cost_defect {ι : Type*} [Fintype ι] {p A : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (hA : 0 < A)
    (w z : ι → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hz : ∑ i, w i * z i = 0) (hbound : ∀ i, |z i| ≤ A) :
    (p - 1) * (2 - p) * (2 : ℝ) ^ (p - 3) * A ^ (p - 2) *
        (∑ i, ∑ j, w i * w j * (|z i| - |z j|) ^ 2) ≤
      (∑ i, ∑ j, w i * w j * |z i - z j| ^ p) -
        2 ^ (p - 1) * (∑ i, w i * |z i| ^ p) := by
  let a := p - 1
  let C := (p - 1) * (2 - p) * (2 : ℝ) ^ (p - 3) * A ^ (p - 2)
  let R := (2 : ℝ) ^ (a - 1)
  let f (i : ι) := signedPower a (z i)
  have ha : 0 < a := sub_pos.mpr hp
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have he : a + 1 = p := sub_add_cancel p 1
  have hC : a * (1 - a) * (2 : ℝ) ^ (a - 2) * A ^ (a - 1) = C := by
    dsimp [a, C]
    rw [show 1 - (p - 1) = 2 - p by ring, show p - 1 - 2 = p - 3 by ring,
      show p - 1 - 1 = p - 2 by ring]
  have h (i j : ι) :
      C * (|z i| - |z j|) ^ 2 ≤ |z i - z j| ^ p -
        R * ((z i - z j) * (f i - f j)) := by
    have h := signed_power_pair_defect ha ha₁ hA (hbound i) (hbound j)
    rw [hC, he] at h
    exact h
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hw₀ i) (hw₀ j))
  have hL :
      (∑ i, ∑ j, w i * w j * (C * (|z i| - |z j|) ^ 2)) =
        C * ∑ i, ∑ j, w i * w j * (|z i| - |z j|) ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR :
      (∑ i, ∑ j, w i * w j * (R * ((z i - z j) * (f i - f j)))) =
        R * ∑ i, ∑ j, w i * w j * ((z i - z j) * (f i - f j)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hrow (i j : ι) : w i * w j * (|z i - z j| ^ p - R * ((z i - z j) * (f i - f j))) =
      w i * w j * |z i - z j| ^ p - w i * w j * (R * ((z i - z j) * (f i - f j))) :=
    mul_sub _ _ _
  simp only [hrow, Finset.sum_sub_distrib] at hsum
  rw [hL, hR, pair_product_sum w z f hw hz] at hsum
  simp only [f, signedPower_product ha.le, he] at hsum
  have hpow : R * 2 = 2 ^ (p - 1) := by
    dsimp [R]
    calc
      (2 : ℝ) ^ (a - 1) * 2 = (2 : ℝ) ^ (a - 1 + 1) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      _ = (2 : ℝ) ^ (p - 1) := by rw [sub_add_cancel]
  rwa [← mul_assoc, hpow] at hsum

end SimpleGraph.LpHullGap
