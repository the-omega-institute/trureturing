/- GID: D5/S3/QuantumBounds/LandauIdentity/Involutions
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/LandauIdentity/Involutions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the CHSH square for finite complex matrix involutions. -/

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.Basic

namespace D5.S3.QuantumBounds.LandauIdentity

open scoped Kronecker

/-- The square of the four-term CHSH matrix is four times the identity minus the
tensor product of the local commutators for any four matrix involutions. -/
theorem landau_identity_of_sq_eq_one {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀ ^ 2 = 1) (hA₁ : A₁ ^ 2 = 1)
    (hB₀ : B₀ ^ 2 = 1) (hB₁ : B₁ ^ 2 = 1) :
    let S := A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁
    let C := -((A₀ * A₁ - A₁ * A₀) ⊗ₖ (B₀ * B₁ - B₁ * B₀))
    S ^ 2 = 4 • (1 : Matrix (m × n) (m × n) ℂ) + C := by
  dsimp
  have hCommutatorTensor :
      (A₀ * A₁ - A₁ * A₀) ⊗ₖ (B₀ * B₁ - B₁ * B₀) =
        (A₀ * A₁) ⊗ₖ (B₀ * B₁) - (A₀ * A₁) ⊗ₖ (B₁ * B₀) -
          (A₁ * A₀) ⊗ₖ (B₀ * B₁) + (A₁ * A₀) ⊗ₖ (B₁ * B₀) := by
    ext i j
    simp
    ring
  rw [hCommutatorTensor]
  simp only [pow_two, sub_mul, mul_sub, add_mul, mul_add]
  simp only [← Matrix.mul_kronecker_mul]
  simp only [← pow_two, hA₀, hA₁, hB₀, hB₁, Matrix.one_kronecker_one]
  abel

end D5.S3.QuantumBounds.LandauIdentity
