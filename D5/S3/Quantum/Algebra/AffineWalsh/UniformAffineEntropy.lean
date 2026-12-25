/- GID: D5/S3/Quantum/Algebra/AffineWalsh/UniformAffineEntropy
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/UniformAffineEntropy
   mirror-E: none(waiver:matrix-transformations)
   anchors: []
   utility: none
   digest: Under a uniform cell prior the output Shannon entropy is twice the affine support rank in bits. -/

import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Algebra.AffineWalsh

open FiniteAffine

/-- On uniformly chosen cells, the output mass is the fiber cardinality divided by 64. -/
private theorem uniform_affine_output_mass (f : Affine) (y : Cell) :
    (∑ x : Cell, if eval f x = y then (1 / 64 : ℝ) else 0) =
      (Fintype.card {x : Cell // eval f x = y} : ℝ) / 64 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  ring

/-- The uniform input induces exactly two Shannon bits per live axis. -/
theorem uniform_affine_output_entropy_bits (f : Affine) :
    (∑ y ∈ Finset.univ.image (eval f),
      Real.negMulLog (∑ x : Cell, if eval f x = y then (1 / 64 : ℝ) else 0)) /
        Real.log 2 = 2 * (rank f : ℝ) := by
  have positive : (0 : ℝ) < 4 ^ rank f := by positivity
  have hRank : rank f ≤ 3 := by
    simpa [rank] using Finset.card_le_univ (s := support f)
  have hMass (y : Cell) (hy : y ∈ Finset.univ.image (eval f)) :
      (∑ x : Cell, if eval f x = y then (1 / 64 : ℝ) else 0) = (4 ^ rank f : ℝ)⁻¹ := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hy
    rw [uniform_affine_output_mass, fiber_card f ⟨x, hx⟩, Nat.cast_pow, Nat.cast_ofNat]
    have hSize : (4 : ℝ) ^ (3 - rank f) * 4 ^ rank f = 64 := by
      rw [← pow_add, Nat.sub_add_cancel hRank]
      norm_num
    field_simp
    exact hSize
  have hSum :
      (∑ y ∈ Finset.univ.image (eval f),
        Real.negMulLog (∑ x : Cell, if eval f x = y then (1 / 64 : ℝ) else 0)) =
      ∑ _y ∈ Finset.univ.image (eval f), Real.negMulLog ((4 ^ rank f : ℝ)⁻¹) := by
    exact Finset.sum_congr rfl (fun y hy => congrArg Real.negMulLog (hMass y hy))
  rw [hSum, Finset.sum_const, nsmul_eq_mul, image_card, Nat.cast_pow, Nat.cast_ofNat,
      Real.negMulLog_def]
  dsimp only
  rw [Real.log_inv]
  have hCancel : (4 : ℝ) ^ rank f * (-((4 : ℝ) ^ rank f)⁻¹ * -Real.log ((4 : ℝ) ^ rank f)) =
      Real.log ((4 : ℝ) ^ rank f) := by field_simp
  rw [hCancel, Real.log_pow, show Real.log 4 = 2 * Real.log 2 by
    simpa only [show (4 : ℝ) = 2 ^ 2 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 2]
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp

end D5.S3.Quantum.Algebra.AffineWalsh
