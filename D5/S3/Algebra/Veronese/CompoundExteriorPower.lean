/- GID: D5/S3/Algebra/Veronese/CompoundExteriorPower
   generality: G
   mirror-B: D5/B/S3/Algebra/Veronese/CompoundExteriorPower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The characteristic polynomial of a matrix of ordered minors equals that of its exterior power. -/

import D5.S3.Algebra.Veronese.PrincipalMinors
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

namespace D5.S3.Algebra.Veronese.CompoundExteriorPower

open PrincipalMinors Matrix

private def indexEquiv (n k : ℕ) : MinorIndex n k ≃ Set.powersetCard (Fin n) k :=
  (show MinorIndex n k ≃ (Fin k ↪o Fin n) from
    { toFun := fun r => OrderEmbedding.ofStrictMono r.val r.property
      invFun := fun e => ⟨e, e.strictMono⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext; rfl }).trans Set.powersetCard.ofFinEmbEquiv

private theorem indexEquiv_apply (n k : ℕ) (r : MinorIndex n k) (i : Fin k) :
    (Set.powersetCard.ofFinEmbEquiv.symm (indexEquiv n k r)) i = r.val i := by
  unfold indexEquiv
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem compound_reindex_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    reindex (indexEquiv n k) (indexEquiv n k) (compound A k) =
      LinearMap.toMatrix ((Pi.basisFun ℝ (Fin n)).exteriorPower k)
        ((Pi.basisFun ℝ (Fin n)).exteriorPower k) (exteriorPower.map k A.toLin') := by
  classical
  ext r c
  obtain ⟨r, rfl⟩ := (indexEquiv n k).surjective r
  obtain ⟨c, rfl⟩ := (indexEquiv n k).surjective c
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, compound]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [indexEquiv_apply, Module.Basis.coord_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply]

/-- Ordered minors give the characteristic polynomial of the exterior power in the
coordinate basis of increasing tuples. -/
theorem compound_charpoly_eq_exteriorPower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (compound A k).charpoly = (exteriorPower.map k A.toLin').charpoly := by
  classical
  have h := congrArg Matrix.charpoly (compound_reindex_eq A k)
  rwa [Matrix.charpoly_reindex, LinearMap.charpoly_toMatrix] at h

end D5.S3.Algebra.Veronese.CompoundExteriorPower
