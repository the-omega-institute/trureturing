/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshInsertion
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh insertion for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshSubdivision

namespace CompatibleTriangulations

open Set

theorem ctPartialMesh_single {I : Type} {p : I → CTPoint} {a b c : I}
    (h : ctDet (p a) (p b) (p c) ≠ 0) :
    ctPartialMesh p (ctArea p ({a,b,c} : Set I)) {a,b,c} {{a,b,c}} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [mem_singleton_iff] at hS
    exact ⟨a,b,c,hS,h⟩
  · intro i
    simp only [mem_singleton_iff, exists_eq_left]
  · intro x
    simp only [mem_singleton_iff, exists_eq_left]
  · intro S hS U hU
    simp only [mem_singleton_iff] at hS hU
    simp only [hS,hU,inter_self]

end CompatibleTriangulations
