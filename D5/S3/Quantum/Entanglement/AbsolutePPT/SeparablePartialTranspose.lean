/- GID: D5/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose
   mirror-E: none(waiver:shared-generic-primitives)
   anchors: []
   utility: none
   digest: Second-factor partial transpose sends the separable cone into the positive semidefinite cone. -/

import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
import D5.S3.Resource.CompositeCones

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open D5.S3.Resource.CompositeCones (separableCone)
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)

namespace D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose

/-- The second-factor partial transpose of a finite separable matrix is positive semidefinite. -/
theorem separableCone_partialTranspose_posSemidef {m n : ℕ}
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hW : separableCone W) : (partialTranspose W).PosSemidef := by
  rcases hW with ⟨k, A, B, hAB, rfl⟩
  have hterm : ∀ i : Fin k, (partialTranspose (A i ⊗ₖ B i)).PosSemidef := by
    intro i
    have heq : partialTranspose (A i ⊗ₖ B i) = A i ⊗ₖ (B i).transpose := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [partialTranspose, Matrix.kronecker_apply]
    rw [heq]
    exact (hAB i).1.kronecker (hAB i).2.transpose
  have hs := Matrix.posSemidef_sum (s := (Finset.univ : Finset (Fin k)))
    (x := fun i : Fin k => partialTranspose (A i ⊗ₖ B i)) (by
      intro i hi
      exact hterm i)
  have hlin : partialTranspose (∑ i, A i ⊗ₖ B i) =
      ∑ i, partialTranspose (A i ⊗ₖ B i) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [partialTranspose, Matrix.sum_apply]
  rw [hlin]
  exact hs

end D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose
