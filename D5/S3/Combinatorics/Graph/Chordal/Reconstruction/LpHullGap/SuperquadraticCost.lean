/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SuperquadraticCost
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A scalar powered pair-cost saving above exponent two. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.DualPairCost
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ScalarPairCost
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Superquadratic scalar cost -/

namespace SimpleGraph.LpHullGap

open private signedPower signedPower_product pair_product_sum from
  D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ScalarPairCost

private theorem weighted_holder {ι : Type*} [Fintype ι] {p q : ℝ} (hpq : p.HolderConjugate q)
    (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (x i * y i)) ≤
      (∑ i, w i * |x i| ^ p) ^ (1 / p) * (∑ i, w i * |y i| ^ q) ^ (1 / q) := by
  let f i := w i ^ (1 / p) * x i
  let g i := w i ^ (1 / q) * y i
  have hf (i : ι) : |f i| ^ p = w i * |x i| ^ p := by
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw i) _),
      Real.mul_rpow (Real.rpow_nonneg (hw i) _) (abs_nonneg _),
      ← Real.rpow_mul (hw i), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hg (i : ι) : |g i| ^ q = w i * |y i| ^ q := by
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw i) _),
      Real.mul_rpow (Real.rpow_nonneg (hw i) _) (abs_nonneg _),
      ← Real.rpow_mul (hw i), one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
  have he (i : ι) : f i * g i = w i * (x i * y i) := by
    have hpow : w i ^ (1 / p) * w i ^ (1 / q) = w i := by
      rw [← Real.rpow_add' (hw i) (by rw [hpq.one_div_add_one_div]; norm_num),
        hpq.one_div_add_one_div, div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.rpow_one]
    dsimp [f, g]
    rw [show w i ^ (1 / p) * x i * (w i ^ (1 / q) * y i) =
      (w i ^ (1 / p) * w i ^ (1 / q)) * (x i * y i) by ring, hpow]
  simpa only [hf, hg, he] using Real.inner_le_Lp_mul_Lq Finset.univ f g hpq

private theorem signedPower_abs_pow {p q : ℝ} (hpq : p.HolderConjugate q) (x : ℝ) :
    |signedPower (p - 1) x| ^ q = |x| ^ p := by
  have hprod : (p - 1) * q = p := by
    rw [hpq.conjugate_eq]
    field_simp [sub_ne_zero.mpr hpq.lt.ne']
  have he : |signedPower (p - 1) x| = |x| ^ (p - 1) := by
    by_cases hx : x < 0
    · rw [signedPower, ite_eq_left hx, abs_neg, abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) _),
        abs_of_neg hx]
    · rw [signedPower, ite_eq_right hx, abs_of_nonneg (Real.rpow_nonneg (le_of_not_gt hx) _),
        abs_of_nonneg (le_of_not_gt hx)]
  rw [he, ← Real.rpow_mul (abs_nonneg _), hprod]

/-- A lower bound on all atom weights gives a strict correction to the dual
estimate for the powered cost at the barycenter when `p > 2`. -/
theorem scalar_pair_cost_gt_two {ι : Type*} [Fintype ι] {p τ : ℝ} (hp : 2 < p)
    (w z : ι → ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hw₀ : ∀ i, τ ≤ w i)
    (hw : ∑ i, w i = 1) (hz : ∑ i, w i * z i = 0) :
    2 * (∑ i, w i * |z i| ^ p) *
      (1 + (p - 1) * (1 - (2 : ℝ) ^ (p / (p - 1) - 2)) * τ) ≤
      ∑ i, ∑ j, w i * w j * |z i - z j| ^ p := by
  let q := p / (p - 1)
  have hp₁ : 1 < p := by linarith
  have hp' : 0 < p := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp₁).mpr rfl
  have hq₂ : q < 2 := by
    change p / (p - 1) < 2
    apply (div_lt_iff₀ (sub_pos.mpr hp₁)).mpr
    linarith
  have hq' : 0 < q := hpq.symm.pos
  let u i := signedPower (p - 1) (z i)
  let M := 2 * ∑ i, w i * |z i| ^ p
  let c : ℝ := 1 - 2 ^ (q - 2)
  let t := 1 - c * τ
  let P := ∑ i, ∑ j, w i * w j * |z i - z j| ^ p
  let Q := ∑ i, ∑ j, w i * w j * |u i - u j| ^ q
  have hw' (i : ι) : 0 ≤ w i := hτ.trans (hw₀ i)
  have hpow_le : (2 : ℝ) ^ (q - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (sub_nonpos.mpr hq₂.le)
  have hc : 0 ≤ c := sub_nonneg.mpr hpow_le
  have hc' : c < 1 := by dsimp [c]; linarith only [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (q - 2)]
  have hcτ : 0 ≤ c * τ := mul_nonneg hc hτ
  have ht : 0 < t := sub_pos.mpr ((mul_le_of_le_one_right hc hτ₁).trans_lt hc')
  have ht₁ : t ≤ 1 := sub_le_self _ hcτ
  have hM : 0 ≤ M := mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw' i) (Real.rpow_nonneg (abs_nonneg _) _))
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw' i) (hw' j)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw' i) (hw' j)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hQbound : Q ≤ M * t := by
    have h := dual_pair_cost_bound hpq.symm.lt.le hq₂ w u hτ hw₀ hw
    simp only [u, signedPower_abs_pow hpq] at h
    have he : (2 : ℝ) ^ (q - 1) = 2 * 2 ^ (q - 2) := by
      rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [he] at h
    change Q ≤ _ at h
    exact h.trans_eq (by dsimp only [M, t, c]; ring)
  have hpair : (∑ i, ∑ j, w i * w j * ((z i - z j) * (u i - u j))) = M := by
    rw [pair_product_sum w z u hw hz]
    simp [u, signedPower_product (sub_nonneg.mpr hp₁.le), M]
  have hHolder : M ≤ P ^ (1 / p) * Q ^ (1 / q) := by
    rw [← hpair]
    simpa only [Fintype.sum_prod_type] using
      weighted_holder hpq (fun ij : ι × ι => w ij.1 * w ij.2) (fun ij => z ij.1 - z ij.2)
        (fun ij => u ij.1 - u ij.2) (fun ij => mul_nonneg (hw' _) (hw' _))
  change M * (1 + (p - 1) * c * τ) ≤ P
  rcases hM.eq_or_lt with hM₀ | hMpos
  · simpa [← hM₀] using hP
  have h := hHolder.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hQ hQbound (by positivity)) (Real.rpow_nonneg hP _))
  have hqratio : (1 / q) * p = p - 1 := by
    change (1 / (p / (p - 1))) * p = p - 1
    field_simp [hp'.ne', sub_ne_zero.mpr hp₁.ne']
  have hraised := Real.rpow_le_rpow hM h hp'.le
  rw [Real.mul_rpow (Real.rpow_nonneg hP _) (Real.rpow_nonneg (mul_nonneg hM ht.le) _),
    ← Real.rpow_mul hP, one_div_mul_cancel hp'.ne', Real.rpow_one,
    ← Real.rpow_mul (mul_nonneg hM ht.le), hqratio, Real.mul_rpow hM ht.le] at hraised
  have hMP : M ^ p = M * M ^ (p - 1) := by
    calc
      M ^ p = M ^ (1 + (p - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hMpos, Real.rpow_one]
  rw [hMP] at hraised
  have hcancel : M ≤ P * t ^ (p - 1) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hMpos (p - 1))).mp
    calc
      _ ≤ P * (M ^ (p - 1) * t ^ (p - 1)) := by
        exact hraised
      _ = _ := by ring
  have harbor : 1 + c * τ ≤ t⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ ht).mpr
    change (1 + c * τ) * (1 - c * τ) ≤ 1
    nlinarith only [sq_nonneg (c * τ)]
  have hBern : 1 + (p - 1) * c * τ ≤ (t⁻¹) ^ (p - 1) := by
    have hB := one_add_mul_self_le_rpow_one_add (s := c * τ) (by linarith) (p := p - 1) (by linarith)
    convert hB.trans (Real.rpow_le_rpow (by linarith : 0 ≤ 1 + c * τ) harbor (by linarith)) using 1
    ring
  calc
    _ ≤ M * (t⁻¹) ^ (p - 1) := mul_le_mul_of_nonneg_left hBern hM
    _ ≤ (P * t ^ (p - 1)) * (t⁻¹) ^ (p - 1) :=
      mul_le_mul_of_nonneg_right hcancel (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _)
    _ = P := by
      rw [mul_assoc, ← Real.mul_rpow ht.le (inv_nonneg.mpr ht.le), mul_inv_cancel₀ ht.ne', Real.one_rpow, mul_one]

end SimpleGraph.LpHullGap
