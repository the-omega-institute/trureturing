/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ScalarPairCost
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A scalar pair-cost inequality for powers between one and two. -/

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar pair costs for powers up to two -/

namespace SimpleGraph.LpHullGap

private noncomputable def signedPower (a x : ℝ) : ℝ :=
  if x < 0 then -(-x) ^ a else x ^ a

private theorem signedPower_product {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    x * signedPower a x = |x| ^ (a + 1) := by
  by_cases h : x < 0
  · rw [signedPower, ite_eq_left h, abs_of_neg h, Real.rpow_add (neg_pos.mpr h), Real.rpow_one]
    ring
  · have hx : 0 ≤ x := le_of_not_gt h
    rw [signedPower, ite_eq_right h, abs_of_nonneg hx]
    by_cases hx' : x = 0
    · simp [hx', Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
    · rw [Real.rpow_add (lt_of_le_of_ne hx (Ne.symm hx')), Real.rpow_one, mul_comm]

private theorem pow_sub_le {a u v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : 0 ≤ u) (huv : u ≤ v) :
    v ^ a - u ^ a ≤ (v - u) ^ a := by
  have h := Real.rpow_add_le_add_rpow hu (sub_nonneg.mpr huv) ha ha'
  rw [add_sub_cancel] at h
  linarith only [h]

private theorem signedPower_pair_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (x y : ℝ) :
    (x - y) * (signedPower a x - signedPower a y) ≤ 2 ^ (1 - a) * |x - y| ^ (a + 1) := by
  wlog hxy : x ≤ y generalizing x y
  · have h := this y x (le_of_not_ge hxy)
    rw [abs_sub_comm y x, show (y - x) * (signedPower a y - signedPower a x) =
      (x - y) * (signedPower a x - signedPower a y) by ring] at h
    exact h
  rw [show (x - y) * (signedPower a x - signedPower a y) =
    (y - x) * (signedPower a y - signedPower a x) by ring, abs_of_nonpos (sub_nonpos.mpr hxy),
    neg_sub]
  by_cases hEq : y - x = 0
  · simp [hEq, Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
  have hpos : 0 < y - x := lt_of_le_of_ne (sub_nonneg.mpr hxy) (Ne.symm hEq)
  have hOne : (1 : ℝ) ≤ 2 ^ (1 - a) := Real.one_le_rpow (by norm_num) (by linarith)
  have hdiff : signedPower a y - signedPower a x ≤ 2 ^ (1 - a) * (y - x) ^ a := by
    unfold signedPower
    by_cases hy : y < 0
    · rw [ite_eq_left hy, ite_eq_left (hxy.trans_lt hy)]
      have h := pow_sub_le ha ha' (neg_nonneg.mpr hy.le) (neg_le_neg hxy)
      rw [show -x - -y = y - x by ring] at h
      exact (show -(-y) ^ a - -(-x) ^ a ≤ (y - x) ^ a by linarith only [h]).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hpos.le _) hOne)
    · rw [ite_eq_right hy]
      by_cases hx : x < 0
      · rw [ite_eq_left hx]
        have h := (Real.concaveOn_rpow ha ha').2 (show -x ∈ Set.Ici (0 : ℝ) from neg_nonneg.mpr hx.le)
          (show y ∈ Set.Ici (0 : ℝ) from le_of_not_gt hy)
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
          (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
        change (1 / 2) * (-x) ^ a + (1 / 2) * y ^ a ≤ ((1 / 2) * -x + (1 / 2) * y) ^ a at h
        rw [show (1 / 2 : ℝ) * -x + (1 / 2) * y = (1 / 2) * (y - x) by ring,
          Real.mul_rpow (by norm_num) hpos.le, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1)
            (by norm_num : (0 : ℝ) ≤ 2), Real.one_rpow] at h
        have he : (2 : ℝ) ^ (1 - a) = 2 * (1 / 2 ^ a) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_eq_mul_inv, one_div]
        rw [he]
        linarith only [h, show 2 * (1 / (2 : ℝ) ^ a) * (y - x) ^ a =
          2 * (1 / (2 : ℝ) ^ a * (y - x) ^ a) by ring]
      · rw [ite_eq_right hx]
        exact (pow_sub_le ha ha' (le_of_not_gt hx) hxy).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hpos.le _) hOne)
  simpa only [Real.rpow_add hpos, Real.rpow_one, mul_left_comm, mul_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hdiff hpos.le

private theorem pair_product_sum {ι : Type*} [Fintype ι]
    (w z f : ι → ℝ) (hw : ∑ i, w i = 1) (hz : ∑ i, w i * z i = 0) :
    (∑ i, ∑ j, w i * w j * ((z i - z j) * (f i - f j))) = 2 * ∑ i, w i * (z i * f i) := by
  have factor (u v : ι → ℝ) :
      (∑ i, ∑ j, w i * w j * (u i * v j)) = (∑ i, w i * u i) * (∑ j, w j * v j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = (∑ i, ∑ j, w i * w j * ((z i * f i) * 1)) -
          (∑ i, ∑ j, w i * w j * (z i * f j)) -
          (∑ i, ∑ j, w i * w j * (f i * z j)) +
          (∑ i, ∑ j, w i * w j * (1 * (z j * f j))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [factor (fun i => z i * f i) (fun _ => 1), factor z f, factor f z,
        factor (fun _ => 1) (fun i => z i * f i)]
      simp only [mul_one, hw, hz, zero_mul, mul_zero, sub_zero, one_mul, two_mul]

/-- For a centered finite real law, the pair cost controls the one-site cost
with the factor `2^(p-1)` for every `1 ≤ p ≤ 2`. -/
theorem scalar_pair_cost_le_two {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (w z : ι → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hz : ∑ i, w i * z i = 0) :
    2 ^ (p - 1) * (∑ i, w i * |z i| ^ p) ≤ ∑ i, ∑ j, w i * w j * |z i - z j| ^ p := by
  let a := p - 1
  have ha : 0 ≤ a := sub_nonneg.mpr hp
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hap : a + 1 = p := sub_add_cancel p 1
  have point (i j : ι) := signedPower_pair_le ha ha' (z i) (z j)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (point i j) (mul_nonneg (hw₀ i) (hw₀ j))
  rw [pair_product_sum w z (fun i => signedPower a (z i)) hw hz] at h
  simp_rw [signedPower_product ha, hap] at h
  have he : (∑ i, ∑ j, w i * w j * ((2 : ℝ) ^ (1 - a) * |z i - z j| ^ p)) =
      2 ^ (1 - a) * (∑ i, ∑ j, w i * w j * |z i - z j| ^ p) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he] at h
  have hpow : (2 : ℝ) ^ (p - 1) * 2 ^ (1 - a) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp [a]
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - a))).mp
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (1 - a)), hpow]
  exact h

end SimpleGraph.LpHullGap
