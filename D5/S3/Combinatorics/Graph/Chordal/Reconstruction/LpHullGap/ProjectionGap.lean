/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionGap
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sign projection lower bound strictly exceeds the chordal reconstruction cap. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ProjectionMoments
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignProjection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The strict projection gap in every dimension at least 23 -/

namespace SimpleGraph.LpHullGap

open scoped BigOperators ENNReal

private theorem cube_lower_from_moments {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (x : CoordinateSpace p d) :
    ((signMean (fun _ : Fin d => 1)) ^ (2 - p) *
      ((d : ℝ) / (3 - 2 / d)) ^ (p - 1)) ^ (1 / p) * ‖x‖ ≤
        (d : ℝ) ^ (1 / p) * signMean x := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  let n : ℝ := d
  let A := signMean (fun _ : Fin d => 1)
  let K : ℝ := 3 - 2 / n
  let L := ∑ i, |x i|
  let T := ∑ i, (x i) ^ 2
  let E := signMean x
  have hn : 0 < n := Nat.cast_pos.mpr hd
  have hn₁ : 1 ≤ n := by
    change (1 : ℝ) ≤ (d : ℝ)
    exact_mod_cast (show 1 ≤ d by omega)
  have hK : 0 < K := by
    have hh : (2 : ℝ) / n ≤ 2 := (div_le_iff₀ hn).2 (by linarith)
    dsimp [K]
    linarith
  have hp' : 0 < p := by linarith
  have hA : 0 ≤ A := cubeMean_nonneg fun _ => abs_nonneg _
  have hE : 0 ≤ E := cubeMean_nonneg fun _ => abs_nonneg _
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : A * L ≤ n * E := by
    rw [mul_comm n]
    exact (div_le_iff₀ hn).mp (signMean_ge_uniform_mul_sum_abs hd x)
  have h₂ : n * (n / K) * T ≤ (n * E) ^ 2 := by
    have h := signMean_fourth_moment_lower hd x
    change Real.sqrt T / Real.sqrt K ≤ E at h
    have ht : Real.sqrt T ≤ E * Real.sqrt K := (div_le_iff₀ (Real.sqrt_pos.mpr hK)).mp h
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg T) ht 2
    rw [Real.sq_sqrt hT, mul_pow, Real.sq_sqrt hK.le] at hsq
    calc
      n * (n / K) * T = n ^ 2 * (T / K) := by ring
      _ ≤ n ^ 2 * E ^ 2 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hK).mpr hsq) (sq_nonneg _)
      _ = (n * E) ^ 2 := by ring
  have hmoment : ‖x‖ ^ p ≤ L ^ (2 - p) * T ^ (p - 1) := by
    rw [coordinate_norm_rpow hp']
    simpa only [sq_abs, L, T] using
      coordinate_moment_interpolation (fun i => |x i|) (fun _ => abs_nonneg _) hp hp₂
  let b := A ^ (2 - p) * (n / K) ^ (p - 1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h := sign_moment_interpolation hL hT (mul_nonneg hn.le hE) hA
    (show 0 ≤ n * (n / K) by positivity) hp hp₂ h₁ h₂
  rw [Real.mul_rpow hn.le (by positivity), Real.mul_rpow hn.le hE] at h
  have hh : n ^ (p - 1) * (b * ‖x‖ ^ p) ≤ n ^ p * E ^ p := by
    calc
      _ ≤ n ^ (p - 1) * (b * (L ^ (2 - p) * T ^ (p - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmoment hb) (Real.rpow_nonneg hn.le _)
      _ ≤ _ := by
        convert h using 1
        dsimp [b]
        ring
  change b ^ (1 / p) * ‖x‖ ≤ n ^ (1 / p) * E
  apply (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg hb _) (norm_nonneg x))
    (mul_nonneg (Real.rpow_nonneg hn.le _) hE) hp').mp
  rw [Real.mul_rpow (Real.rpow_nonneg hb _) (norm_nonneg _),
    Real.mul_rpow (Real.rpow_nonneg hn.le _) hE, ← Real.rpow_mul hb, ← Real.rpow_mul hn.le,
    one_div_mul_cancel hp'.ne', Real.rpow_one, Real.rpow_one]
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hn (p - 1))).mp
  calc
    _ ≤ n ^ p * E ^ p := hh
    _ = _ := by
      have he : n ^ (p - 1) * n = n ^ p := by
        simpa only [Real.rpow_one, show p - 1 + 1 = p by ring] using
          (Real.rpow_add hn (p - 1) 1).symm
      rw [← mul_assoc, he]

/-- Every normalized sign lower bound in these dimensions exceeds the
diameter-based chordal cap, including at the two endpoint exponents. -/
theorem chordal_cap_lt_absProjConst {d : ℕ} (hd : 23 ≤ d) {p : ℝ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
    2 * (2 * (d : ℝ) / (d + 1)) ^ (1 / p) < absProjConst (CoordinateSpace p d) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  let n : ℝ := d
  let a := 2 * n / (n + 1)
  let K : ℝ := 3 - 2 / n
  let A := signMean (fun _ : Fin d => 1)
  have hn : 23 ≤ n := by
    change (23 : ℝ) ≤ (d : ℝ)
    exact_mod_cast hd
  have hn₀ : 0 < n := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hK : 0 < K := by
    have hh : (2 : ℝ) / n ≤ 1 := (div_le_iff₀ hn₀).2 (by linarith)
    dsimp [K]
    linarith
  have hA : 2 * a < A := by
    dsimp [A, a]
    rw [signMean_ones_eq_signConstant (by omega : 0 < d)]
    by_cases h : d ≤ 24
    · have hnum : 2 * (2 * n / (n + 1)) ≤ 96 / 25 := by
        have h' : n ≤ 24 := by
          change (d : ℝ) ≤ 24
          exact_mod_cast h
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0 < n + 1)).mpr
        linarith
      have hc : Nat.choose 22 11 = 705432 := by
        rw [Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 22)]
        norm_num [Nat.factorial]
      have h23 : (96 : ℝ) / 25 < signConstant 23 := by norm_num [signConstant, hc]
      exact hnum.trans_lt (h23.trans_le (signConstant_mono hd))
    · have hnum : 2 * (2 * n / (n + 1)) < 4 := by
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ (by positivity : 0 < n + 1)).mpr
        linarith
      refine hnum.trans_le ((?_ : (4 : ℝ) ≤ signConstant 25).trans
        (signConstant_mono (by omega : 25 ≤ d)))
      have hc : Nat.choose 24 12 = 2704156 := by
        rw [Nat.choose_eq_factorial_div_factorial (by decide : 12 ≤ 24)]
        norm_num [Nat.factorial]
      norm_num [signConstant, hc]
  have hB : 4 * a < n / K := by
    have hklt : K < 3 := by dsimp [K]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hn₀]
    dsimp [a]
    rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) hK).2
    have ht : 4 * 2 * K < n + 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right ht hn₀]
  have hcmp := strict_interpolated_comparison ha hp hp₂ hA hB
  have hpos : 0 < (A ^ (2 - p) * (n / K) ^ (p - 1)) ^ (1 / p) :=
    (show 0 < 2 * a ^ (1 / p) by positivity).trans hcmp
  exact hcmp.trans_le (sign_bound_le_absProjConst (by omega : 0 < d) hp hpos
    (cube_lower_from_moments (by omega : 0 < d) hp hp₂))

end SimpleGraph.LpHullGap
