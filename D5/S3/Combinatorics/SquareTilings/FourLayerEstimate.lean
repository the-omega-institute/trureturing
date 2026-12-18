/- GID: D5/S3/Combinatorics/SquareTilings/FourLayerEstimate
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop four layer estimate for the enumeration of square tilings of the binary cube. -/

import Mathlib

/-! Develop four layer estimate for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

theorem gkw_fourth_power_sum_bound {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^4 ≤ (s.card : ℝ)^3 * ∑ i ∈ s, (a i)^4 := by
  have hCS (b : ι → ℝ) : (∑ i ∈ s, b i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (b i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) b
  have h₁ := hCS a
  have h₂ := hCS fun i => (a i)^2
  have hcard : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  calc
    _ = ((∑ i ∈ s, a i)^2)^2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (a i)^2)^2 := by
      gcongr
    _ = (s.card : ℝ)^2 * (∑ i ∈ s, (a i)^2)^2 := by ring
    _ ≤ (s.card : ℝ)^2 * ((s.card : ℝ) * ∑ i ∈ s, ((a i)^2)^2) := by
      gcongr
    _ = _ := by simp only [← pow_mul]; ring

theorem gkw_log_four_layer_bound {count families holes : ℝ}
    (hF : 0 < families) (hH : 0 < holes)
    (hCount : families ^ 4 ≤ holes ^ 3 * count) :
    4 * Real.log families - 3 * Real.log holes ≤ Real.log count := by
  have hcount : 0 < count := by
    exact pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos hF _) hCount)
      (le_of_lt (pow_pos hH _))
  have hlog := Real.log_le_log (pow_pos hF 4) hCount
  rw [Real.log_mul (pow_ne_zero _ hH.ne') hcount.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem gkw_tendsto_log_two_step :
    Tendsto (fun d : ℕ => Real.log (d + 2) - Real.log d) atTop (𝓝 0) := by
  exact (Real.tendsto_log_comp_add_sub_log 2).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))


theorem gkw_sparse_subset_bound (n h : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    θ ^ h * (∑ j ∈ Finset.range (h + 1), (n.choose j : ℝ)) ≤ (1 + θ) ^ n := by
  have hMain (j : ℕ) (hj : j ∈ Finset.range (h + 1)) :
      θ ^ h * (n.choose j : ℝ) ≤ θ ^ j * (n.choose j : ℝ) :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hθ.le hθ₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  have hBound : ∑ j ∈ Finset.range (h + 1), θ ^ j * (n.choose j : ℝ) ≤
      ∑ j ∈ Finset.range (max n h + 1), θ ^ j * (n.choose j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => by
      positivity
  have hFull : ∑ j ∈ Finset.range (max n h + 1), θ ^ j * (n.choose j : ℝ) =
      ∑ j ∈ Finset.range (n + 1), θ ^ j * (n.choose j : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hj
    have hj' : n < j := by simpa [Finset.mem_range] using hj
    simp [Nat.choose_eq_zero_of_lt hj']
  have hAdd : ∑ j ∈ Finset.range (n + 1), θ ^ j * (n.choose j : ℝ) = (1 + θ) ^ n := by
    simpa [add_comm θ 1] using (add_pow θ 1 n).symm
  exact (Finset.sum_le_sum hMain).trans (hBound.trans_eq (hFull.trans hAdd))


theorem gkw_sparse_subset_log_le (n h : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    Real.log (∑ j ∈ Finset.range (h + 1), (n.choose j : ℝ)) ≤
      (n : ℝ) * Real.log (1 + θ) - (h : ℝ) * Real.log θ := by
  have hSum : 0 < ∑ j ∈ Finset.range (h + 1), (n.choose j : ℝ) := by
    apply lt_of_lt_of_le (show 0 < (n.choose 0 : ℝ) by simp)
    exact Finset.single_le_sum (fun j _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  have hlog := Real.log_le_log (mul_pos (pow_pos hθ h) hSum)
    (gkw_sparse_subset_bound n h hθ hθ₁)
  rw [Real.log_mul (pow_ne_zero _ hθ.ne') hSum.ne', Real.log_pow, Real.log_pow] at hlog
  linarith

end GKW
