/- GID: D5/S3/QuantumBounds/Designs/YangQubitHellinger/Projector
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/YangQubitHellinger/Projector
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify the four-factor average as the orthogonal symmetric projector of trace five. -/

import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Tensor
import Mathlib.LinearAlgebra.Matrix.Hermitian

open Matrix
open scoped BigOperators

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

theorem reorder_mul (σ τ : Equiv.Perm (Fin 4)) (u : FourWord) :
    reorder σ (reorder τ u) = reorder (τ * σ) u := by
  simp only [reorder, wordFn_wordTuple]
  rfl

theorem swapMatrix_mulVec (σ : Equiv.Perm (Fin 4)) (z : FourWord → ℂ) (u : FourWord) :
    (swapMatrix σ *ᵥ z) u = z (reorder σ u) := by
  simp [Matrix.mulVec, dotProduct, swapMatrix, ite_mul]

theorem projector_mulVec (z : FourWord → ℂ) (u : FourWord) :
    (symmetricProjector4 *ᵥ z) u = (24 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), z (reorder σ u) := by
  unfold symmetricProjector4
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp only [swapMatrix_mulVec]

def IsSymmetric4 (z : FourWord → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 4)) (u : FourWord), z (reorder σ u) = z u

theorem projector_image_symmetric (z : FourWord → ℂ) : IsSymmetric4 (symmetricProjector4 *ᵥ z) := by
  intro τ u
  simp only [projector_mulVec, reorder_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => z (reorder σ u))

theorem projector_fixes_symmetric (z : FourWord → ℂ) (hz : IsSymmetric4 z) :
    symmetricProjector4 *ᵥ z = z := by
  ext u
  change ∀ (σ : Equiv.Perm (Fin 4)) (u : FourWord), z (reorder σ u) = z u at hz
  simp only [projector_mulVec, hz, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.factorial, nsmul_eq_mul]
  norm_num
  ring

theorem projector_fixed_iff (z : FourWord → ℂ) :
    symmetricProjector4 *ᵥ z = z ↔ IsSymmetric4 z := by
  constructor
  · intro h
    rw [← h]
    exact projector_image_symmetric z
  · exact projector_fixes_symmetric z

theorem projector_hermitian : symmetricProjector4.IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, projector_entry, permCount_eq]
  by_cases h : weight u = weight v
  · simp [h]
  · simp [h, Ne.symm h]

theorem projector_trace : trace symmetricProjector4 = 5 := by
  unfold Matrix.trace Matrix.diag
  simp only [projector_entry, permCount_eq, ite_true, Fintype.sum_prod_type,
    Fin.sum_univ_two, weight, Fin.val_zero, Fin.val_one]
  norm_num [Nat.factorial]

theorem projector_idempotent : symmetricProjector4 * symmetricProjector4 = symmetricProjector4 := by
  apply Matrix.mulVec_injective
  funext z
  rw [← Matrix.mulVec_mulVec]
  exact (projector_fixed_iff _).mpr (projector_image_symmetric z)

/-- The permutation average is the orthogonal projection of trace five. -/
theorem projector_orthogonal_trace :
    symmetricProjector4.IsHermitian ∧
      symmetricProjector4 * symmetricProjector4 = symmetricProjector4 ∧
      trace symmetricProjector4 = 5 :=
  ⟨projector_hermitian, projector_idempotent, projector_trace⟩

end D5.S3.QuantumBounds.Designs.YangQubitHellinger
