/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshFlip
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh flip for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FlipUnchanged

namespace CompatibleTriangulations

open Set

private theorem flip_labels_inter {I : Type} {a b c d : I}
    (hc : c ≠ b) (hca : c ≠ a) (hcd : c ≠ d) :
    ({b,c,d} : Set I) ∩ {b,d,a} = {b,d} := by
  ext i
  simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hi,hj⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hj.elim hc (Or.elim · hcd hca)).elim
    · exact Or.inr rfl
  · tauto

theorem ctMesh_flip {I : Type} {p : I → CTPoint} {R : Set CTPoint}
    {T : Set (Set I)} (hp : ctGeneral p) {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hm : ctMesh p R (insert ({a,b,c} : Set I) (insert {a,c,d} T)))
    (cross : (openSegment ℝ (p a) (p c) ∩ openSegment ℝ (p b) (p d)).Nonempty)
    (hT : ∀ U ∈ T, U ≠ {a,b,c} ∧ U ≠ {a,c,d}) :
    ctMesh p R (insert ({b,c,d} : Set I) (insert {b,d,a} T)) := by
  obtain ⟨hc,_,hi⟩ := diagonal_flip_quad hp hp (fun _ _ _ => ⟨Iff.rfl,Iff.rfl⟩)
    hab hac had hbc hbd cross
  have labels : ({a,b,c} : Set I) ∪ {a,c,d} = {b,c,d} ∪ {b,d,a} := by
    ext i
    simp only [mem_union,mem_insert_iff,mem_singleton_iff]
    tauto
  have shared : ctArea p ({b,c,d} : Set I) ∩ ctArea p {b,d,a} =
      ctArea p (({b,c,d} : Set I) ∩ {b,d,a}) := by
    rw [hi,flip_labels_inter hbc.symm hac.symm hcd,ctArea,image_insert_eq,
      image_singleton,convexHull_pair]
  refine ctMesh_replace_pair p R T _ _ _ _ hm hc labels ?_ ?_ shared
  · intro S hS
    rcases (show S = {b,c,d} ∨ S = {b,d,a} by simpa using hS) with rfl | rfl
    · exact ⟨b,c,d,rfl,hp.2 _ _ _ hbc hcd hbd.symm⟩
    · exact ⟨b,d,a,rfl,hp.2 _ _ _ hbd had.symm hab⟩
  · intro S hS U hU
    rcases (show S = {b,c,d} ∨ S = {b,d,a} by simpa using hS) with rfl | rfl
    · exact flipped_face_inter_unchanged hp hab hac had hbc hbd hcd hm cross hU
        (hT U hU).1 (hT U hU).2
    · have e₁ : ({c,d,a} : Set I) = {a,c,d} := by
        ext i
        simp only [mem_insert_iff,mem_singleton_iff]
        tauto
      have e₂ : ({c,a,b} : Set I) = {a,b,c} := by
        ext i
        simp only [mem_insert_iff,mem_singleton_iff]
        tauto
      have e₃ : ({d,a,b} : Set I) = {b,d,a} := by
        ext i
        simp only [mem_insert_iff,mem_singleton_iff]
        tauto
      have hm' : ctMesh p R (insert ({c,d,a} : Set I) (insert {c,a,b} T)) := by
        rwa [e₁,e₂,insert_comm]
      have cross' :
          (openSegment ℝ (p c) (p a) ∩ openSegment ℝ (p d) (p b)).Nonempty := by
        rw [openSegment_symm ℝ (p c),openSegment_symm ℝ (p d)]
        exact cross
      rw [← e₃]
      exact flipped_face_inter_unchanged hp hcd hac.symm hbc.symm had.symm hbd.symm hab
        hm' cross' hU (by simpa only [e₁] using (hT U hU).2)
        (by simpa only [e₂] using (hT U hU).1)

end CompatibleTriangulations
