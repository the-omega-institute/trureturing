/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exponential bounds for products along consecutive cohort layers. -/

import OmegaBuild.Commands
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite-height Banach reconstruction -/

compile_only_with_mathlib

namespace SimpleGraph

/-- The sum of the products over all nonempty initial segments of a list. -/
def cohortPathCount : List ℕ → ℕ
  | [] => 0
  | n :: tail => n * (1 + cohortPathCount tail)

private theorem count_le_pow {a : ℝ} (ha : 4 / 3 ≤ a)
    (ha₂ : 2 ≤ a ^ 2) (ha₃ : 3 ≤ a ^ 3) (n : ℕ) : (n : ℝ) ≤ a ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | (_ | (_ | n))
    · norm_num
      linarith
    · exact ha₂
    · exact ha₃
    · have hn : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 3 by omega)
      have hn' : ((n + 3 : ℕ) : ℝ) + 1 ≤ (4 / 3) * ((n + 3 : ℕ) : ℝ) := by linarith
      rw [pow_succ, Nat.cast_succ]
      calc
        _ ≤ (4 / 3) * ((n + 3 : ℕ) : ℝ) := hn'
        _ ≤ a * ((n + 3 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ a * a ^ (n + 3) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := mul_comm _ _

private theorem count_le_exponential {a C : ℝ} (ha : 1 ≤ a) (hC : 2 ≤ C)
    (hc : 1 ≤ C * (a - 1)) (hp : ∀ n : ℕ, (n : ℝ) ≤ a ^ n)
    (ns : List ℕ) : (cohortPathCount ns : ℝ) ≤ C * (a ^ ns.sum - 1) := by
  induction ns with
  | nil => simp [cohortPathCount]
  | cons n ns ih =>
    simp only [cohortPathCount, List.sum_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_add]
    calc
      _ ≤ (n : ℝ) * (1 + C * (a ^ ns.sum - 1)) := by gcongr
      _ ≤ C * (a ^ n * a ^ ns.sum - 1) := by
        have hpow : 1 ≤ a ^ ns.sum := one_le_pow₀ ha
        have hC0 : 0 ≤ C := by linarith
        rcases n with _ | (_ | n)
        · simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul]
          exact mul_nonneg hC0 (sub_nonneg.mpr hpow)
        · simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_one]
          have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ a ^ ns.sum by positivity)
          nlinarith
        · have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
          have hcredit : 0 ≤ (((n + 2 : ℕ) : ℝ) - 2) * (C - 1) := by
            exact mul_nonneg (by linarith) (by linarith)
          have hmul := mul_le_mul_of_nonneg_right (hp (n + 2)) (show 0 ≤ C * a ^ ns.sum by positivity)
          nlinarith

private theorem cube_root_three_cube : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 3 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private theorem cube_root_three_ge : (4 : ℝ) / 3 ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show (3 : ℕ) ≠ 0 by decide)).mp
  rw [cube_root_three_cube]
  norm_num

private theorem cube_root_three_sq : (2 : ℝ) ≤ ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show (3 : ℕ) ≠ 0 by decide)).mp
  rw [pow_right_comm, cube_root_three_cube]
  norm_num

/-- The cohort-path bound with base three halves. -/
theorem cohort_path_count_le_three_halves (ns : List ℕ) {h : ℕ} (hs : ns.sum ≤ h) :
    (cohortPathCount ns : ℝ) ≤ 2 * ((3 / 2 : ℝ) ^ h - 1) := by
  refine (count_le_exponential (a := 3 / 2) (C := 2) (by norm_num) (by norm_num) (by norm_num)
    (count_le_pow (by norm_num) (by norm_num) (by norm_num)) ns).trans ?_
  gcongr
  norm_num

/-- The cohort-path bound with base the real cube root of three. -/
theorem cohort_path_count_le_cube_root_three (ns : List ℕ) {h : ℕ} (hs : ns.sum ≤ h) :
    (cohortPathCount ns : ℝ) ≤ 3 * ((3 : ℝ) ^ ((h : ℝ) / 3) - 1) := by
  let a := (3 : ℝ) ^ ((1 : ℝ) / 3)
  have ha : 1 ≤ a := by dsimp [a]; linarith [cube_root_three_ge]
  have hc : 1 ≤ 3 * (a - 1) := by dsimp [a]; linarith [cube_root_three_ge]
  have hp := count_le_pow cube_root_three_ge cube_root_three_sq (le_of_eq cube_root_three_cube.symm)
  rw [show (h : ℝ) / 3 = (1 / 3 : ℝ) * (h : ℝ) by ring,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  exact (count_le_exponential ha (by norm_num) hc hp ns).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀ ha hs) _) (by norm_num))

end SimpleGraph
