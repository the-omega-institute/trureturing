/- GID: D5/S3/Geometry/PlanarTriangulation/Definitions
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full planar meshes and the literal replacement of one diagonal by another. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Set.Card

namespace D5.S3.Geometry.PlanarTriangulation

abbrev Point := Fin 2 → ℝ

def GeneralPosition (P : Set Point) : Prop :=
  ∀ S : Set Point, S ⊆ P → S.ncard = 3 →
    AffineIndependent ℝ (fun p : S => (p : Point))

def FullMesh (P : Set Point) (T : Set (Set Point)) : Prop :=
  (∀ S ∈ T, S ⊆ P ∧ S.ncard = 3) ∧
  (∀ p ∈ P, ∃ S ∈ T, p ∈ S) ∧
  (∀ x ∈ convexHull ℝ P, ∃ S ∈ T, x ∈ convexHull ℝ S) ∧
  (∀ S ∈ T, ∀ U ∈ T, convexHull ℝ S ∩ convexHull ℝ U = convexHull ℝ (S ∩ U))

def omissions (P A : Set Point) : Set (Set Point) :=
  {S | ∃ a ∈ A, S = P \ {a}}

def DiagonalFlip (P : Set Point) (T U : Set (Set Point)) : Prop :=
  ∃ A B : Set Point,
    A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧ A.ncard = 2 ∧ B.ncard = 2 ∧
    (convexHull ℝ A ∩ convexHull ℝ B).Nonempty ∧
    omissions (A ∪ B) A ⊆ T ∧
    Disjoint T (omissions (A ∪ B) B) ∧
    U = (T \ omissions (A ∪ B) A) ∪ omissions (A ∪ B) B

end D5.S3.Geometry.PlanarTriangulation
