/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Model
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: General position, supporting lines and compatible straight-line meshes. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Set.Card

namespace CompatibleTriangulations

abbrev CTPoint := ℝ × ℝ

def ctDet (a b c : CTPoint) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def ctArea {I : Type} (p : I → CTPoint) (S : Set I) : Set CTPoint :=
  convexHull ℝ (p '' S)

def ctMesh {I : Type} (p : I → CTPoint) (R : Set CTPoint) (T : Set (Set I)) : Prop :=
  Function.Injective p ∧
  (∀ S ∈ T, ∃ a b c, S = {a,b,c} ∧ ctDet (p a) (p b) (p c) ≠ 0) ∧
  (∀ i, ∃ S ∈ T, i ∈ S) ∧
  (∀ x, x ∈ R ↔ ∃ S ∈ T, x ∈ ctArea p S) ∧
  ∀ S ∈ T, ∀ U ∈ T, ctArea p S ∩ ctArea p U = ctArea p (S ∩ U)

def ctGeneral {I : Type} (p : I → CTPoint) : Prop :=
  Function.Injective p ∧
  ∀ i j k, i ≠ j → j ≠ k → k ≠ i → ctDet (p i) (p j) (p k) ≠ 0

def ctBoundary {I : Type} (p : I → CTPoint) : Set I :=
  {i | ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
    ∀ j, u * (p j).1 + v * (p j).2 ≤ u * (p i).1 + v * (p i).2}

def ctCompatible {I : Type} (p q : I → CTPoint) : Prop :=
  ∃ T, ctMesh p (convexHull ℝ (Set.range p)) T ∧
    ctMesh q (convexHull ℝ (Set.range q)) T

end CompatibleTriangulations
