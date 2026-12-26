/- GID: D5/S3/CharacterSums/DirichletTrianglePerron
   generality: I
   mirror-B: D5/B/S3/CharacterSums/DirichletTrianglePerron
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer endpoints identify triangular character sums with the sieve. -/

import D5.S3.CharacterSums.DirichletTriangleExplicit
import D5.S3.Arith.PrimitiveRoot.CharacterSieve

/-! Integer endpoints connect the inclusive analytic sum to the strict sieve sum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators

namespace D5.S3.CharacterSums.DirichletTrianglePerron

/-- At an integer endpoint the inclusive sum agrees with the sieve's strict sum. -/
theorem characterTriangle_nat (p : ℕ) (χ : DirichletCharacter ℂ p) :
    characterTriangle χ p =
      D5.S3.Arith.PrimitiveRoot.CharacterSieve.smoothedCharacterSum p χ := by
  classical
  let f (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) *
    χ n * (1 - (n : ℂ) / p)
  have hrange : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hf : (∑ n ∈ Finset.Icc 1 p, f n) = ∑ n ∈ Finset.range (p + 1), f n := by
    rw [hrange, Finset.sum_insert (by simp)]
    simp [f]
  have hp : f p = 0 := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [f]
    · simp [f, Nat.cast_ne_zero.mpr hp]
  change (∑ n ∈ Finset.Icc 1 ⌊(p : ℝ)⌋₊, f n) = _
  rw [Nat.floor_natCast, hf, Finset.sum_range_succ, hp, add_zero]
  unfold D5.S3.Arith.PrimitiveRoot.CharacterSieve.smoothedCharacterSum
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [f]
  ring


end D5.S3.CharacterSums.DirichletTrianglePerron
