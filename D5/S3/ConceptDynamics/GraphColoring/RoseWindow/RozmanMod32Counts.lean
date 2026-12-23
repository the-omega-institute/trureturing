/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanMod32Counts
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanMod32
import Mathlib.Tactic.NormNum

/-! Signed residue classes on the interval of positive odd labels. -/

namespace Rozman38798

theorem signedResidueClass_neg {m : ℕ} (hm : 0 < m) (z : ℤ) :
    signedResidueClass m (-z) = signedResidueClass m z := by
  unfold signedResidueClass
  rw [Int.neg_emod]
  split
  · rename_i hd
    rw [Int.emod_eq_zero_of_dvd hd]
  · rename_i hd
    have hnonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hrefl : (((m : ℤ).natAbs : ℤ) - z % (m : ℤ)).toNat =
        m - (z % (m : ℤ)).toNat := by omega
    rw [hrefl]
    dsimp only
    rw [Nat.sub_sub_self (show (z % (m : ℤ)).toNat ≤ m by omega), min_comm]

private theorem signed_class_in_block {m : ℕ} (hm : m = 8 ∨ m = 16 ∨ m = 32)
    (b i : ℕ) (hi : i < m / 4) :
    signedResidueClass m (2 * (((m / 4 * b + i : ℕ) : ℤ)) + 1) =
      if b % 2 = 0 then i else m / 4 - 1 - i := by
  rcases hm with rfl | rfl | rfl <;>
    norm_num [signedResidueClass, Nat.cast_add, Nat.cast_mul] at hi ⊢ <;>
    split <;> rename_i parity <;> simp only [min_def] <;> split <;> omega

/-- Every block of `m/4` consecutive positive odd labels, starting at the first
label of such a block, represents each signed class once. -/
private theorem class_block {m j : ℕ}
    (hm : m = 8 ∨ m = 16 ∨ m = 32) (hj : j < m / 4) (b : ℕ) :
    ∑ i ∈ Finset.range (m / 4),
      (if signedResidueClass m (2 * (((m / 4 * b + i : ℕ) : ℤ)) + 1) = j then 1 else 0) = 1 := by
  by_cases hb : b % 2 = 0
  · calc
      _ = ∑ i ∈ Finset.range (m / 4), (if i = j then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [signed_class_in_block hm b i (Finset.mem_range.mp hi), ite_eq_left hb]
      _ = 1 := by simp [hj]
  · calc
      _ = ∑ i ∈ Finset.range (m / 4), (if i = m / 4 - 1 - j then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [signed_class_in_block hm b i (Finset.mem_range.mp hi), ite_eq_right hb]
        have hi' := Finset.mem_range.mp hi
        have eq : m / 4 - 1 - i = j ↔ i = m / 4 - 1 - j := by omega
        simp only [eq]
      _ = 1 := by
        have hj' : m / 4 - 1 - j < m / 4 := by omega
        simp [hj']

/-- In the positive odd labels from 1 to `48*t-1`, each signed class has
`(96/m)*t` members. -/
theorem positiveOddClassCount {m j : ℕ}
    (hm : m = 8 ∨ m = 16 ∨ m = 32) (hj : j < m / 4) (t : ℕ) :
    ∑ i : Fin (24 * t),
      (if signedResidueClass m (2 * (i.val : ℤ) + 1) = j then 1 else 0) =
        (96 / m) * t := by
  let membership (i : ℕ) : ℕ :=
    if signedResidueClass m (2 * (i : ℤ) + 1) = j then 1 else 0
  change (∑ i : Fin (24 * t), membership i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  have blocks (n : ℕ) : ∑ i ∈ Finset.range (m / 4 * n), membership i = n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      exact congrArg (n + ·) (class_block hm hj n)
  have length : 24 * t = m / 4 * ((96 / m) * t) := by
    rcases hm with rfl | rfl | rfl <;> omega
  exact length ▸ blocks ((96 / m) * t)

end Rozman38798
