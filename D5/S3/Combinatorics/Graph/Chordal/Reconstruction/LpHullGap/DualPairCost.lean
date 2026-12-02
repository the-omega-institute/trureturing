/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/DualPairCost
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dual pair-cost saving from the least site weight. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.CosinePair
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Dual pair-cost estimate -/

namespace SimpleGraph.LpHullGap

private theorem ordered_power_pair {q x y : ℝ} (hq : 1 ≤ q) (hq₂ : q ≤ 2)
    (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x + y) ^ q + (x - y) ^ q ≤ 2 * x ^ q + ((2 : ℝ) ^ q - 2) * y ^ q := by
  let f (t : ℝ) := (t + y) ^ q + (t - y) ^ q - 2 * t ^ q
  have deriv_f (t : ℝ) : HasDerivAt f
      (q * ((t + y) ^ (q - 1) + (t - y) ^ (q - 1) - 2 * t ^ (q - 1))) t := by
    have h₁ := (hasDerivAt_id t).add_const y |>.rpow_const (p := q) (Or.inr hq)
    have h₂ := (hasDerivAt_id t).sub_const y |>.rpow_const (p := q) (Or.inr hq)
    have h₃ := (hasDerivAt_id t).rpow_const (p := q) (Or.inr hq)
    convert (h₁.add h₂).sub (h₃.const_mul 2) using 1
    · funext a
      rfl
    · simp only [id_eq, one_mul]
      ring
  have hanti : AntitoneOn f (Set.Ici y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici y)
    · exact (continuous_iff_continuousAt.mpr fun t => (deriv_f t).continuousAt).continuousOn
    · exact fun t _ => (deriv_f t).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : y ≤ t := interior_subset ht
    have hmid := (Real.concaveOn_rpow (sub_nonneg.mpr hq) (by linarith : q - 1 ≤ 1)).2
      (show t + y ∈ Set.Ici (0 : ℝ) from add_nonneg (hy.trans ht') hy)
      (show t - y ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr ht')
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    change (1 / 2) * (t + y) ^ (q - 1) + (1 / 2) * (t - y) ^ (q - 1) ≤
      ((1 / 2) * (t + y) + (1 / 2) * (t - y)) ^ (q - 1) at hmid
    rw [show (1 / 2 : ℝ) * (t + y) + (1 / 2) * (t - y) = t by ring] at hmid
    rw [(deriv_f t).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    linarith only [hmid]
  have h := hanti (show y ∈ Set.Ici y by simp) (show x ∈ Set.Ici y from hxy) hxy
  dsimp [f] at h
  rw [sub_self, Real.zero_rpow (by linarith : q ≠ 0), ← two_mul,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy] at h
  linarith only [h, show ((2 : ℝ) ^ q - 2) * y ^ q = 2 ^ q * y ^ q - 2 * y ^ q by ring]

private theorem absolute_pair_sum {q : ℝ} (x y : ℝ) :
    |x + y| ^ q + |x - y| ^ q = (|x| + |y|) ^ q + abs (|x| - |y|) ^ q := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_neg hy, show x + -y = x - y by ring,
      show x - -y = x + y by ring, abs_of_nonneg (sub_nonneg.mpr (hy.le.trans hx)), add_comm]
  · rw [abs_of_neg hx, abs_of_nonneg hy, show -x + y = -(x - y) by ring,
      show -x - y = -(x + y) by ring, abs_neg, abs_of_nonpos (sub_nonpos.mpr (hx.le.trans hy)), add_comm]
  · rw [abs_of_neg hx, abs_of_neg hy, show -x + -y = -(x + y) by ring,
      show -x - -y = -(x - y) by ring, abs_neg, abs_of_nonpos (add_nonpos hx.le hy.le)]

private theorem pair_defect {q : ℝ} (hq : 1 ≤ q) (hq₂ : q ≤ 2) (x y : ℝ) :
    |x + y| ^ q + |x - y| ^ q ≤
      2 * (|x| ^ q + |y| ^ q) - (4 - (2 : ℝ) ^ q) * (min |x| |y|) ^ q := by
  rw [absolute_pair_sum]
  rcases le_total |y| |x| with h | h
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    have he := ordered_power_pair hq hq₂ (abs_nonneg y) h
    linarith only [he, show (4 - (2 : ℝ) ^ q) * |y| ^ q =
      4 * |y| ^ q - 2 ^ q * |y| ^ q by ring,
      show ((2 : ℝ) ^ q - 2) * |y| ^ q = 2 ^ q * |y| ^ q - 2 * |y| ^ q by ring]
  · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), add_comm |x| |y|]
    have he := ordered_power_pair hq hq₂ (abs_nonneg x) h
    linarith only [he, show (4 - (2 : ℝ) ^ q) * |x| ^ q =
      4 * |x| ^ q - 2 ^ q * |x| ^ q by ring,
      show ((2 : ℝ) ^ q - 2) * |x| ^ q = 2 ^ q * |x| ^ q - 2 * |x| ^ q by ring]

/-- The dual powered pair cost falls below twice the one-site cost by a
diagonal saving controlled by any nonnegative lower bound on the site weights. -/
theorem dual_pair_cost_bound {ι : Type*} [Fintype ι] {q τ : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (w u : ι → ℝ) (hτ : 0 ≤ τ) (hw₀ : ∀ i, τ ≤ w i) (hw : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i * w j * |u i - u j| ^ q) ≤
      (2 - (2 - (2 : ℝ) ^ (q - 1)) * τ) * ∑ i, w i * |u i| ^ q := by
  classical
  have hq₀ : 0 < q := by linarith
  let f (i : ι) := |u i| ^ q
  let L := ∑ i, w i * f i
  let c := 4 - (2 : ℝ) ^ q
  let lower (i j : ι) := (min |u i| |u j|) ^ q
  have hc : 0 ≤ c := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq₂.le
    norm_num at h
    exact sub_nonneg.mpr h
  have hpositive (i j : ι) : 0 ≤ w i * w j := mul_nonneg (hτ.trans (hw₀ i)) (hτ.trans (hw₀ j))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (pair_defect hq hq₂.le (u i) (u j)) (hpositive i j)
  have hL (v : ι → ι → ℝ) :
      ∑ i, ∑ j, w i * w j * (2 * (f i + f j) - c * v i j) =
        4 * L - c * ∑ i, ∑ j, w i * w j * v i j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have he₁ : (∑ i, ∑ j, w i * w j * (2 * (f i + f j))) = 4 * L := by
      have hrow (i : ι) : (∑ j, w i * w j * (2 * (f i + f j))) =
          2 * (w i * f i + w i * L) := by
        calc
          _ = ∑ j, ((2 * (w i * f i)) * w j + (2 * w i) * (w j * f j)) := by
            exact Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
            dsimp [L]
            ring
      simp_rw [hrow, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
      change 2 * (L + L) = 4 * L
      ring
    have he₂ : (∑ i, ∑ j, w i * w j * (c * v i j)) =
        c * ∑ i, ∑ j, w i * w j * v i j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he₁, he₂]
  have hDiag : τ * L ≤ ∑ i, ∑ j, w i * w j * lower i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => w i * w j * lower i j)
      (fun j _ => mul_nonneg (hpositive i j)
        (Real.rpow_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) _)) (Finset.mem_univ i)
    simp only [lower, min_self] at h
    refine (le_trans ?_ h)
    nlinarith only [mul_nonneg (mul_nonneg (hτ.trans (hw₀ i)) (Real.rpow_nonneg (abs_nonneg (u i)) q))
      (sub_nonneg.mpr (hw₀ i))]
  let S := ∑ i, ∑ j, w i * w j * |u i + u j| ^ q
  let D := ∑ i, ∑ j, w i * w j * |u i - u j| ^ q
  have hDS : D ≤ S := sum_power_difference_le_sum_power_sum hq₀ hq₂ w u
  have hupper : S + D ≤ 4 * L - c * τ * L := by
    have hh : S + D ≤ 4 * L - c * ∑ i, ∑ j, w i * w j * lower i j := by
      rw [show S + D = ∑ i, ∑ j, w i * w j * (|u i + u j| ^ q + |u i - u j| ^ q) by
        simp [S, D, mul_add, Finset.sum_add_distrib]]
      exact hsum.trans_eq (hL lower)
    nlinarith only [hh, mul_le_mul_of_nonneg_left hDiag hc]
  have heq : c = 2 * (2 - (2 : ℝ) ^ (q - 1)) := by
    dsimp [c]
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  change D ≤ (2 - (2 - (2 : ℝ) ^ (q - 1)) * τ) * L
  rw [← show c / 2 = 2 - (2 : ℝ) ^ (q - 1) by linarith only [heq]]
  linarith only [hDS, hupper, show (2 - c / 2 * τ) * L = 2 * L - c * τ * L / 2 by ring]

end SimpleGraph.LpHullGap
