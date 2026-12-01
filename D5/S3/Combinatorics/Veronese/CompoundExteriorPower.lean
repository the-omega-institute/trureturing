/- GID: D5/S3/Combinatorics/Veronese/CompoundExteriorPower
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Veronese/CompoundExteriorPower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The characteristic polynomial of a matrix of ordered minors equals that of its exterior power. -/

import D5.S3.Combinatorics.Veronese.PrincipalMinors
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

namespace D5.S3.Combinatorics.Veronese.CompoundExteriorPower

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

/-- The matrix of ordered minors, with coefficients in an arbitrary commutative ring. -/
def orderedMinors {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Matrix (MinorIndex n k) (MinorIndex n k) R :=
  fun r c => (A.submatrix r.val c.val).det

private theorem compound_reindex_eq {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    {n : ℕ} (b : Module.Basis (Fin n) R V) (f : Module.End R V) (k : ℕ) :
    reindex (indexEquiv n k) (indexEquiv n k) (orderedMinors (LinearMap.toMatrix b b f) k) =
      LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k) (exteriorPower.map k f) := by
  classical
  ext r c
  obtain ⟨r, rfl⟩ := (indexEquiv n k).surjective r
  obtain ⟨c, rfl⟩ := (indexEquiv n k).surjective c
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, orderedMinors]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [indexEquiv_apply, Module.Basis.coord_apply, LinearMap.toMatrix_apply]

/-- The ordered minors of an endomorphism in any finite ordered basis give the
characteristic polynomial of its exterior power. -/
theorem minors_charpoly_eq_exteriorPower {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    [FiniteDimensional R V] {n : ℕ} (b : Module.Basis (Fin n) R V) (f : Module.End R V) (k : ℕ) :
    (orderedMinors (LinearMap.toMatrix b b f) k).charpoly = (exteriorPower.map k f).charpoly := by
  classical
  rw [← Matrix.charpoly_reindex (indexEquiv n k), compound_reindex_eq, LinearMap.charpoly_toMatrix]

/-- Ordered minors give the characteristic polynomial of the exterior power in the
coordinate basis of increasing tuples. -/
theorem compound_charpoly_eq_exteriorPower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (compound A k).charpoly = (exteriorPower.map k A.toLin').charpoly := by
  let b := Pi.basisFun ℝ (Fin n)
  have h := minors_charpoly_eq_exteriorPower b (A.toLin b b) k
  rw [LinearMap.toMatrix_toLin, Matrix.toLin_eq_toLin'] at h
  exact h

end D5.S3.Combinatorics.Veronese.CompoundExteriorPower
