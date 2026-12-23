/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshThirdFace
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh third face for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshSharedEdge

namespace CompatibleTriangulations

open Set

theorem mesh_no_third_face_on_edge {I : Type} {p : I → CTPoint}
    {R : Set CTPoint} {T : Set (Set I)} (hp : ctGeneral p) (hm : ctMesh p R T)
    {a b c d e : I}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d)
    (hea : e ≠ a) (heb : e ≠ b) (hce : c ≠ e) (hde : d ≠ e)
    (h₁ : ({a,b,c} : Set I) ∈ T) (h₂ : ({a,b,d} : Set I) ∈ T)
    (h₃ : ({a,b,e} : Set I) ∈ T) : False := by
  have flip (x : I) : ctDet (p b) (p a) (p x) = -ctDet (p a) (p b) (p x) := by
    unfold ctDet
    ring
  have labels (x : I) : ({b,a,x} : Set I) = {a,b,x} := by
    ext
    simp only [mem_insert_iff]
    tauto
  have hn₁ := hp.2 a b c hab hcb.symm hca
  have hn₂ := hp.2 a b d hab hdb.symm hda
  have hn₃ := hp.2 a b e hab heb.symm hea
  have contradiction {x y : I} (hx : ctDet (p a) (p b) (p x) < 0)
      (hy : ctDet (p a) (p b) (p y) < 0)
      (hxa : x ≠ a) (hxb : x ≠ b) (hxy : x ≠ y)
      (hX : ({a,b,x} : Set I) ∈ T) (hY : ({a,b,y} : Set I) ∈ T) : False := by
    have hX' : ({b,a,x} : Set I) ∈ T := (labels x).symm ▸ hX
    have hY' : ({b,a,y} : Set I) ∈ T := (labels y).symm ▸ hY
    have hx' : 0 < ctDet (p b) (p a) (p x) := by rw [flip]; linarith
    have hy' : 0 < ctDet (p b) (p a) (p y) := by rw [flip]; linarith
    exact (mesh_shared_edge_opposite hm hX' hY' hxb hxa hxy hx' hy'.ne').not_gt hy'
  rcases lt_or_gt_of_ne hn₁ with hc | hc
  · rcases lt_or_gt_of_ne hn₂ with hd | hd
    · exact contradiction hc hd hca hcb hcd h₁ h₂
    · have he := mesh_shared_edge_opposite hm h₂ h₃ hda hdb hde hd hn₃
      exact contradiction hc he hca hcb hce h₁ h₃
  · have hd := mesh_shared_edge_opposite hm h₁ h₂ hca hcb hcd hc hn₂
    have he := mesh_shared_edge_opposite hm h₁ h₃ hca hcb hce hc hn₃
    exact contradiction hd he hda hdb hde h₂ h₃

end CompatibleTriangulations
