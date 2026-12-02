/- GID: D5/S3/Estimation/DecisionRisk/BinomialCountMomentContrast
   generality: G
   mirror-B: D5/B/S3/Estimation/DecisionRisk/BinomialCountMomentContrast
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first unmatched mixing moment determines every binomial count contrast and its total variation. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
open Finset

namespace D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast

/-- Mixed moment of a finite signed set of weights on real intensities. -/
def mixed {m : ℕ} (w y : Fin m → ℝ) (j k : ℕ) : ℝ :=
  ∑ i, w i * y i ^ j * (1 - y i) ^ k

/-- Signed difference in the mass of the cell with exactly j successes among n trials. -/
def countContrast {m : ℕ} (w y : Fin m → ℝ) (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * mixed w y j (n - j)

private lemma mixed_succ {m : ℕ} (w y : Fin m → ℝ) (j k : ℕ) :
    mixed w y j (k+1) = mixed w y j k - mixed w y (j+1) k := by
  unfold mixed
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ, pow_succ (y i)]
  ring

private lemma mixed_low {m d : ℕ} {w y : Fin m → ℝ}
    (h : ∀ l < d, mixed w y l 0 = 0) {j k : ℕ} (hjk : j+k < d) :
    mixed w y j k = 0 := by
  induction k generalizing j with
  | zero => exact h j (by omega)
  | succ k ih =>
    rw [mixed_succ, ih (j := j) (by omega), ih (j := j+1) (by omega), sub_zero]

private lemma mixed_top {m d : ℕ} {w y : Fin m → ℝ}
    (h : ∀ l < d, mixed w y l 0 = 0) {j k : ℕ} (hjk : j+k = d) :
    mixed w y j k = (-1 : ℝ) ^ k * mixed w y d 0 := by
  induction k generalizing j with
  | zero =>
    have e : j = d := by omega
    simp [e]
  | succ k ih =>
    rw [mixed_succ, mixed_low h (by omega : j+k < d), ih (j := j+1) (by omega), pow_succ]
    ring

/-- Matching all lower moments cancels every earlier count law. At the first tested
degree, the signed cells alternate with the binomial coefficients and their half-L1
norm is the exact total variation for the difference of two mixing probability laws. -/
theorem count_contrast_at_first_unmatched_moment {m d : ℕ} (w y : Fin m → ℝ)
    (h : ∀ l < d, mixed w y l 0 = 0) :
    (∀ n < d, ∀ j ≤ n, countContrast w y n j = 0) ∧
    (∀ j ≤ d, countContrast w y d j =
      (d.choose j : ℝ) * (-1 : ℝ) ^ (d-j) * mixed w y d 0) ∧
    (∑ j ∈ range (d+1), |countContrast w y d j|) / 2 =
      2 ^ d * |mixed w y d 0| / 2 := by
  have cells (j : ℕ) (hj : j ≤ d) : countContrast w y d j =
      (d.choose j : ℝ) * (-1 : ℝ) ^ (d-j) * mixed w y d 0 := by
    unfold countContrast
    rw [mixed_top h (by omega : j + (d-j) = d)]
    ring
  refine ⟨?_, cells, ?_⟩
  · intro n hn j hj
    unfold countContrast
    rw [mixed_low h (by omega : j+(n-j) < d), mul_zero]
  · have absolute (j : ℕ) (hj : j ∈ range (d+1)) :
        |countContrast w y d j| = (d.choose j : ℝ) * |mixed w y d 0| := by
      have hj' := mem_range.mp hj
      rw [cells j (by omega), abs_mul, abs_mul, abs_pow]
      simp
    rw [sum_congr rfl absolute, ← sum_mul]
    have mass : (∑ j ∈ range (d+1), (d.choose j : ℝ)) = (2 : ℝ)^d := by
      exact_mod_cast Nat.sum_range_choose d
    rw [mass]

end D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast
