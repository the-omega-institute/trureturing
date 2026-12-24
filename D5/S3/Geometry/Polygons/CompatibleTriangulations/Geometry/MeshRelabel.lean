/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshRelabel
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh relabel for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.TriangleSigns

namespace CompatibleTriangulations

open Set

theorem ctArea_relabel {I J : Type} (p : I → CTPoint) (f : J ≃ I) (s : Set J) :
    ctArea (p ∘ f) s = ctArea p (f '' s) := by
  simp [ctArea, image_image]

theorem ctArea_face_triangle {I : Type} (p : I → CTPoint) (a b c : I) :
    ctArea p {a,b,c} = convexHull ℝ ({p a,p b,p c} : Set CTPoint) := by
  rw [ctArea, image_insert_eq, image_insert_eq, image_singleton]

theorem ctMesh_relabel {I J : Type} (p : I → CTPoint) (f : J ≃ I)
    (r : Set CTPoint) (faces : Set (Set I)) (h : ctMesh p r faces) :
    ctMesh (p ∘ f) r ((fun s : Set I => f.symm '' s) '' faces) := by
  rcases h with ⟨hp, htri, hlabel, hcover, hinter⟩
  have return_face (s : Set I) : f '' (f.symm '' s) = s := by
    rw [image_image]
    simp
  have face_area (s : Set I) : ctArea (p ∘ f) (f.symm '' s) = ctArea p s := by
    rw [ctArea_relabel, return_face]
  refine ⟨hp.comp f.injective, ?_, ?_, ?_, ?_⟩
  · rintro s ⟨t, ht, rfl⟩
    obtain ⟨a,b,c,rfl,hd⟩ := htri t ht
    refine ⟨f.symm a,f.symm b,f.symm c,?_,?_⟩
    · simp only [image_insert_eq, image_singleton]
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hd
  · intro j
    obtain ⟨s,hs,hm⟩ := hlabel (f j)
    exact ⟨f.symm '' s, ⟨s,hs,rfl⟩, ⟨f j, hm, f.symm_apply_apply j⟩⟩
  · intro x
    rw [hcover]
    constructor
    · rintro ⟨s,hs,hx⟩
      refine ⟨f.symm '' s, ⟨s,hs,rfl⟩, ?_⟩
      rwa [face_area]
    · rintro ⟨_,⟨s,hs,rfl⟩,hx⟩
      exact ⟨s,hs,(face_area s) ▸ hx⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [face_area, face_area, hinter s hs t ht,
      ← image_inter f.symm.injective, face_area]

theorem ctCompatible_relabel {I J : Type} (p q : I → CTPoint) (f : J ≃ I)
    (h : ctCompatible p q) : ctCompatible (p ∘ f) (q ∘ f) := by
  rcases h with ⟨faces,hp,hq⟩
  refine ⟨(fun s : Set I => f.symm '' s) '' faces, ?_, ?_⟩
  · rw [Function.Surjective.range_comp f.surjective]
    exact ctMesh_relabel p f _ _ hp
  · rw [Function.Surjective.range_comp f.surjective]
    exact ctMesh_relabel q f _ _ hq

end CompatibleTriangulations
