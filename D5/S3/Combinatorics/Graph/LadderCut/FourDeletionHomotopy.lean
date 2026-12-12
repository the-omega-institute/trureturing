import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix
import D5.S3.Geometry.Gluing.DiagonalReducedMappingCone
import D5.S3.Geometry.Gluing.OrientedTetrahedronBoundary

/-! # The homotopy type of the four-deletion ladder complex

The geometric attachment class is compared with the signed projected boundary before
the two integral changes of basis are applied to the reduced cone.
-/

set_option autoImplicit false

open Set
open scoped BigOperators ContinuousMap

namespace BipartiteLadder.FourDeletionCokernel

open D5.S3.Geometry
open Gluing.ReducedMappingCone
open CubeSphereWedge
open CompactWedgeFiniteFactor (base)
open SingletonRetractionBasedInverse (BasedEquivalence)

noncomputable section

private abbrev wedgeBase (J : Type) : SphereWedge J :=
  base (fun _ : J => CubeSphereWedge.sphereBase)

private def matrixConeNormalForm {J I R K C : Type}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C]
    (A : Matrix J I ℤ)
    (L : Matrix (R ⊕ C) J ℤ) (L' : Matrix J (R ⊕ C) ℤ)
    (S : Matrix I (R ⊕ K) ℤ) (S' : Matrix (R ⊕ K) I ℤ)
    (hLL' : L * L' = 1) (hL'L : L' * L = 1)
    (hSS' : S * S' = 1) (hS'S : S' * S = 1)
    (h : L * A * S = blockMatrix R K C) :
    BasedEquivalence (target (wedgeBase I) (matrixMap A) (wedgeBase J))
      (mixedSphereWedgeBase K C) := by
  let E := matrixBasedEquivalence L L' hL'L hLL'
  let F := matrixBasedEquivalence S' S hSS' hS'S
  let B := blockMatrix R K C
  have hm : B * S' = L * A := by
    rw [← h, Matrix.mul_assoc, hSS', Matrix.mul_one]
  let H := wedgeHomotopyOfClasses (matrixMap_comp_base L A) (matrixMap_comp_base B S')
    (fun i => by rw [matrixMap_comp_class, matrixMap_comp_class, hm])
  exact chain (targetHomotopyEquivalence (wedgeBase I) (matrixMap A) (wedgeBase _) E).val
    (chain (sourceHomotopyEquivalence (wedgeBase I) (wedgeBase _) _ (matrixMap B) F H)
      (blockMatrixConeEquivalence R K C))

end

end BipartiteLadder.FourDeletionCokernel
