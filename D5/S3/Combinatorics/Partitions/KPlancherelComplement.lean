/- GID: D5/S3/Combinatorics/Partitions/KPlancherelComplement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherelComplement
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The exact stationary probability and its complement symmetry. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.CoefficientPositivity
import D5.S3.Combinatorics.Partitions.KPlancherel.FiniteKernel

/-! The exact stationary probability and its complement symmetry. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

/-- The normalized product of complementary source coefficients is the unique
stationary probability of the projected k-Plancherel chain and is complement invariant. -/
theorem real_stationary_law (hk : 0 < k) :
    let P := fun m μ : Reduced k => (sourceTransition m μ : ℝ)
    let H := fun m : Reduced k => (sourceCoefficient (liftReduced m) : ℝ)
    let w := fun m => H m * H (complement m)
    let π := fun m => w m / ∑ μ, w μ
    StationaryProbability P π ∧ (∀ ν, StationaryProbability P ν → ν = π) ∧
      (∀ m, π (complement m) = π m) := by
  classical
  have rectangleProduct (r : Reduced k) (i : Fin k) :
      sourceCoefficient (fun j => liftReduced r j + rectangle i j) =
        sourceCoefficient (liftReduced r) * sourceCoefficient (rectangle i) := by
    apply rectangleProduct_of_polynomial
    dsimp only
    rw [sourcePolynomial_rectangle]
    exact sourcePolynomial_add_rectangle _ (liftReduced r) i
  have pieri (r : Reduced k) :=
    pieri_of_polynomial hk (liftReduced r) (sourcePolynomial_oneBoxPieri hk r)
  have positive (r : Reduced k) : 0 < sourceCoefficient (liftReduced r) :=
    sourceCoefficient_pos (liftReduced r)
  let : Nonempty (Reduced k) := ⟨fun i => ⟨0, Nat.sub_pos_of_lt i.isLt⟩⟩
  let c : Reduced k ≃ Reduced k :=
    ⟨complement, complement, complement_involutive, complement_involutive⟩
  let H := fun m : Reduced k => (sourceCoefficient (liftReduced m) : ℝ)
  let Q := fun m μ : Reduced k => (columnKernel m μ : ℝ)
  have P_eq : (fun m μ => (sourceTransition m μ : ℝ)) = doob Q H := by
    funext m μ
    rw [sourceTransition_eq_doob m μ rectangleProduct]
    simp only [doob, Function.comp_apply, Rat.cast_mul, Rat.cast_div, Q, H]
  have hQ (m μ : Reduced k) : 0 ≤ Q m μ := by
    apply Rat.cast_nonneg.mpr
    apply Finset.sum_nonneg
    intro i _
    unfold columnWeight
    split
    · exact (sourceCoefficient_rectangle_pos i).le
    · exact zero_le_one
  have hH (m : Reduced k) : 0 < H m := Rat.cast_pos.mpr (positive m)
  have harmonic (m : Reduced k) : ∑ μ, Q m μ * H μ = H m := by
    have h := congrArg (Rat.castHom ℝ) (columnKernel_harmonic m rectangleProduct (pieri m))
    simpa only [map_sum, map_mul, Rat.coe_castHom, Q, H] using h
  have reverses (m μ : Reduced k) : Q m μ = Q (c μ) (c m) := by
    change (columnKernel m μ : ℝ) = (columnKernel (complement μ) (complement m) : ℝ)
    rw [columnKernel_eq_labelledKernel m μ,
      columnKernel_eq_labelledKernel _ _, reducedCycle_complement,
      reducedCycle_complement, ← labelledKernel_reverse]
  have paths (m μ : Reduced k) : Relation.ReflTransGen (fun a b => 0 < doob Q H a b) m μ := by
    rw [← P_eq]
    induction sourceTransition_connected rectangleProduct positive sourceCoefficient_rectangle_pos m μ with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (Rat.cast_pos.mpr h)
  dsimp only
  rw [P_eq]
  exact unique_normalized_product Q H c complement_involutive hQ hH harmonic reverses paths

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
