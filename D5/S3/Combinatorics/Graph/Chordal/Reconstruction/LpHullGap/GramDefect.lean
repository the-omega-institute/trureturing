/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/GramDefect
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalized off-diagonal correlations force a squared Gram defect. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A Gram defect from normalized correlations -/

namespace SimpleGraph.LpHullGap

/-- Squared correlation mass `S` forces squared distance at least
`S / (4 * (1 + S))` from the half-identity, allowing arbitrary nonnegative
column norms. The off-diagonal input is the squared normalized correlation. -/
theorem gram_defect_lower {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (a : ι → ℝ) (ρ : ι → ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    let S := ∑ i, ∑ j, if i = j then 0 else ρ i j ^ 2
    S / (4 * (1 + S)) ≤
      (∑ i, (a i - 1 / 2) ^ 2) + ∑ i, ∑ j, if i = j then 0 else a i * a j * ρ i j ^ 2 := by
  classical
  dsimp only
  let S := ∑ i, ∑ j, if i = j then 0 else ρ i j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by split <;> positivity
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let t := min (a i) (1 / 2)
  have ht : 0 ≤ t := le_min (ha i) (by norm_num)
  have hta (j : ι) : t ≤ a j := (min_le_left ..).trans (hi j (Finset.mem_univ j))
  have hdiag : (t - 1 / 2) ^ 2 ≤ ∑ i, (a i - 1 / 2) ^ 2 := by
    rcases le_total (a i) (1 / 2) with h | h
    · rw [show t = a i from min_eq_left h]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (a j - 1 / 2)) (Finset.mem_univ i)
    · rw [show t = 1 / 2 from min_eq_right h]
      simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hoff :
      t ^ 2 * S ≤ ∑ i, ∑ j, if i = j then 0 else a i * a j * ρ i j ^ 2 := by
    apply (show t ^ 2 * S = ∑ i, ∑ j, t ^ 2 * (if i = j then 0 else ρ i j ^ 2) by
      simp [S, Finset.mul_sum]).le.trans
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i = j
    · simp [h]
    · simp only [ite_eq_right h]
      exact mul_le_mul_of_nonneg_right
        (by rw [pow_two]; exact mul_le_mul (hta i) (hta j) ht (ha i)) (sq_nonneg _)
  refine (show S / (4 * (1 + S)) ≤ (t - 1 / 2) ^ 2 + t ^ 2 * S from ?_).trans (add_le_add hdiag hoff)
  apply (div_le_iff₀ (show 0 < 4 * (1 + S) by linarith)).mpr
  have he : ((t - 1 / 2) ^ 2 + t ^ 2 * S) * (4 * (1 + S)) - S =
      (2 * (1 + S) * t - 1) ^ 2 := by ring
  linarith only [he, sq_nonneg (2 * (1 + S) * t - 1)]

end SimpleGraph.LpHullGap
