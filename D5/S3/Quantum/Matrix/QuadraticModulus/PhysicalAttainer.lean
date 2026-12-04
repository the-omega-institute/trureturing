/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/PhysicalAttainer
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/PhysicalAttainer
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: The evaluated covariance attainer has the original modulus and the actual canonical supported tuple. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.FiberSupport
import D5.S3.Quantum.Matrix.QuadraticModulus.SupportedSource

/-!
# The physical canonical attainer

The same witness attains the explicit support radical, reconstructs the
actual Hermitian original and satisfies both supported source identities.
The modulus is its actual CFC quadratic modulus, not an independently
chosen positive matrix or Kraus covariance.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem blockSquareSum_nonneg (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (W : Matrix ι (Fin 2) ℂ) : 0 ≤ blockSquareSum h B W := by
  apply Finset.sum_nonneg
  intro a _
  have hh := hermitianBlock_isHermitian (h a) (hB a) (fun i => W i a)
  simpa only [hh.eq, pow_two] using
    (Matrix.posSemidef_conjTranspose_mul_self
      (hermitianBlock (h a) (B a) (fun i => W i a))).nonneg

theorem quadraticModulus_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : (quadraticModulus A).IsHermitian :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian

private theorem blockOriginal_modulus_sq (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (W : Matrix ι (Fin 2) ℂ) :
    quadraticModulus (blockOriginal h B W) ^ 2 = blockSquareSum h B W := by
  rw [quadraticModulus_blockOriginal h hB,
    CFC.sq_sqrt _ (blockSquareSum_nonneg h hB W)]

/-- The full same-source canonical conditions hold for the actual
radical-attaining reconstruction, in every covariance rank and every
singular or zero original branch. No actual P or normer is assumed. -/
theorem exists_physical_canonical_attainer (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (F K W₀ : Matrix ι (Fin 2) ℂ)
    (hC : columnCovariance W₀ = columnCovariance F)
    (h₀ : blockCancellation h B W₀ = 0) :
    ∃ W : Matrix ι (Fin 2) ℂ,
      W ∈ compatibleFiber h B (columnCovariance F) ∧
      quadraticModulus (blockOriginal h B W) = quadraticModulus (blockOriginal h B W₀) ∧
      (Kᴴ * W).trace.re = fiberSupportValue h B F K ∧
      (let P := quadraticModulus (blockOriginal h B W₀)
       let hP := quadraticModulus_isHermitian (blockOriginal h B W₀)
       let H := fun a : Fin 2 => hermitianBlock (h a) (B a) (fun i => W i a)
       let V := fun a => H a * supportedInverse hP
       (∀ a, H a * supportProjection hP = H a ∧
         supportProjection hP * H a = H a) ∧
       (∀ a, supportProjection hP * V a = V a ∧
         V a * supportProjection hP = V a ∧
         V a * P = H a ∧ P * (V a)ᴴ = H a) ∧
       (∑ a : Fin 2, (V a)ᴴ * V a) = supportProjection hP) := by
  obtain ⟨W, hW, hm, he⟩ := exists_same_modulus_attainer h hB F K W₀ hC h₀
  refine ⟨W, hW, hm, he, ?_⟩
  dsimp only
  have hsq : (∑ a : Fin 2,
      hermitianBlock (h a) (B a) (fun i => W i a) ^ 2) =
      quadraticModulus (blockOriginal h B W₀) ^ 2 := by
    change blockSquareSum h B W = _
    exact (compatibleFiber_square h hB h₀ (by simpa only [hC] using hW)).trans
      (blockOriginal_modulus_sq h hB W₀).symm
  have hH a := hermitianBlock_isHermitian (h a) (hB a) (fun i => W i a)
  have hcan := actual_canonical_source_identities
    (quadraticModulus_isHermitian (blockOriginal h B W₀)) _ hH hsq
  exact ⟨actual_source_support_crosses
    (quadraticModulus_isHermitian (blockOriginal h B W₀)) _ hH hsq, hcan⟩

end D5.S3.Quantum.Matrix.QuadraticModulus
