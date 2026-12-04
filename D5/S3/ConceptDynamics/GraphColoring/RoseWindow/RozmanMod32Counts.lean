/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanMod32Counts
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanMod32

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

private theorem class_block_small {m : ℕ}
    (hm : m = 8 ∨ m = 16 ∨ m = 32) (j : Fin (m / 4)) (b : Fin 2) :
    ∑ i ∈ Finset.range 8,
      (if signedResidueClass m (2 * (8 * (b.val : ℤ) + (i : ℤ)) + 1) = j.val then 1 else 0) =
        32 / m := by
  rcases hm with rfl | rfl | rfl <;> fin_cases j <;> fin_cases b <;> decide +kernel

private theorem class_block {m j : ℕ}
    (hm : m = 8 ∨ m = 16 ∨ m = 32) (hj : j < m / 4) (b : ℕ) :
    ∑ i ∈ Finset.range 8,
      (if signedResidueClass m (2 * (8 * (b : ℤ) + (i : ℤ)) + 1) = j then 1 else 0) =
        32 / m := by
  have reduce (i : ℕ) :
      signedResidueClass m (2 * (8 * (b : ℤ) + (i : ℤ)) + 1) =
        signedResidueClass m (2 * (8 * ((b % 2 : ℕ) : ℤ) + (i : ℤ)) + 1) := by
    unfold signedResidueClass
    have h : (2 * (8 * (b : ℤ) + (i : ℤ)) + 1) % (m : ℤ) =
        (2 * (8 * ((b % 2 : ℕ) : ℤ) + (i : ℤ)) + 1) % (m : ℤ) := by
      rcases hm with rfl | rfl | rfl <;> omega
    rw [h]
  simp only [reduce]
  exact class_block_small hm ⟨j, hj⟩ ⟨b % 2, Nat.mod_lt _ (by decide)⟩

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
  have blocks (n : ℕ) : ∑ i ∈ Finset.range (8 * n), membership i = (32 / m) * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.mul_succ]
      congr 1
      simpa [membership, Nat.cast_add, Nat.cast_mul] using class_block hm hj n
  rw [show 24 * t = 8 * (3 * t) by omega, blocks]
  rcases hm with rfl | rfl | rfl <;> omega

end Rozman38798
