/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshSharedEdge
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh shared edge for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SharedBaseOverlap
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.DiagonalFlipFaces

namespace CompatibleTriangulations

open Set

private theorem triangle_labels_inter {I : Type} {a b c d : I}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) :
    ({a,b,c} : Set I) ∩ {a,b,d} = {a,b} := by
  ext i
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hi, hj⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hj.elim hca (Or.elim · hcb hcd)).elim
  · tauto

theorem mesh_shared_edge_opposite {I : Type} {p : I → CTPoint}
    {R : Set CTPoint} {T : Set (Set I)} (hmesh : ctMesh p R T)
    {a b c d : I} (hleft : ({a,b,c} : Set I) ∈ T) (hright : ({a,b,d} : Set I) ∈ T)
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d)
    (hc : 0 < ctDet (p a) (p b) (p c))
    (hd : ctDet (p a) (p b) (p d) ≠ 0) :
    ctDet (p a) (p b) (p d) < 0 := by
  refine lt_of_le_of_ne (le_of_not_gt fun hd' => ?_) hd
  obtain ⟨x, hx, hsign⟩ := triangles_overlap_off_common_base _ _ _ _ hc hd'
  have hx' : x ∈ ctArea p ({a,b,c} : Set I) ∩ ctArea p ({a,b,d} : Set I) := by
    simpa only [ctArea_face_triangle] using hx
  rw [hmesh.2.2.2.2 _ hleft _ hright, triangle_labels_inter hca hcb hcd] at hx'
  have hline : x ∈ segment ℝ (p a) (p b) := by
    simpa only [ctArea, image_insert_eq, image_singleton, convexHull_pair] using hx'
  obtain ⟨u,v,_,_,hs,rfl⟩ := hline
  have hu : u = 1-v := by linarith
  subst u
  exact hsign.ne' (ReflexivityWalk.turn_between_self (p a) (p b) v)

end CompatibleTriangulations
