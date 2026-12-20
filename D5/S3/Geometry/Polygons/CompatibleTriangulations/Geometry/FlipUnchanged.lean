/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FlipUnchanged
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Flip unchanged for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FlipContact

namespace CompatibleTriangulations

open Set

private theorem triangle_rotate {I : Type} (a b c : I) :
    ({a,b,c} : Set I) = {b,c,a} := by
  ext i
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

private theorem triangle_swap_last {I : Type} (a b c : I) :
    ({a,b,c} : Set I) = {a,c,b} := by
  ext i
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

private theorem area_mono {I : Type} {p : I → CTPoint} {S T : Set I} (h : S ⊆ T) :
    ctArea p S ⊆ ctArea p T := convexHull_mono (image_mono h)

private theorem transfer_inter_omits_first {I : Type} {U : Set I} {a b c d : I}
    (ha : a ∉ U) : ({a,b,c} : Set I) ∩ U ⊆ ({b,c,d} : Set I) ∩ U := by
  intro i hi
  refine ⟨?_,hi.2⟩
  rcases (show i = a ∨ i = b ∨ i = c by
    simpa only [mem_insert_iff,mem_singleton_iff] using hi.1) with rfl | rfl | rfl
  · exact (ha hi.2).elim
  · simp
  · simp

theorem flipped_face_inter_unchanged {I : Type} {p : I → CTPoint} {R : Set CTPoint}
    {T : Set (Set I)} (hp : ctGeneral p) {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hm : ctMesh p R (insert ({a,b,c} : Set I) (insert {a,c,d} T)))
    (cross : (openSegment ℝ (p a) (p c) ∩ openSegment ℝ (p b) (p d)).Nonempty)
    {U : Set I} (hU : U ∈ T) (hU₁ : U ≠ {a,b,c}) (hU₂ : U ≠ {a,c,d}) :
    ctArea p ({b,c,d} : Set I) ∩ ctArea p U = ctArea p ({b,c,d} ∩ U) := by
  have missing := unchanged_face_omits_diagonal hp hab hac had hbc hbd hcd hm hU hU₁ hU₂
  have transfer (v w z : I) (hav : a ≠ v) (hvw : v ≠ w) (hwa : w ≠ a)
      (hv : (openSegment ℝ (p a) (p w) ∩ openSegment ℝ (p v) (p z)).Nonempty)
      (hmiss : ¬ (a ∈ U ∧ w ∈ U)) {x : CTPoint}
      (hx : x ∈ ctArea p ({v,w,z} : Set I)) (hy : x ∈ ctArea p (({a,v,w} : Set I) ∩ U)) :
      x ∈ ctArea p ({v,w,z} ∩ U) := by
    by_cases ha : a ∈ U
    · have hw : w ∉ U := fun hw => hmiss ⟨ha,hw⟩
      have he := triangle_meets_crossing_quad_side_only_at_vertex (p a) (p v) (p w) (p z)
        (hp.2 _ _ _ hav hvw hwa) hv
      rw [← ctArea_face_triangle] at he
      exact flip_contact_from_one_side hp.1 hav hw he hx hy
    · exact area_mono (transfer_inter_omits_first (d := z) ha) hy
  apply Subset.antisymm
  · rintro x ⟨hnew,hother⟩
    have hcov := (diagonal_flip_quad hp hp (fun _ _ _ => ⟨Iff.rfl,Iff.rfl⟩)
      hab hac had hbc hbd cross).1
    have hold : x ∈ ctArea p ({a,b,c} : Set I) ∪ ctArea p ({a,c,d} : Set I) :=
      hcov.symm ▸ (show x ∈ ctArea p ({b,c,d} : Set I) ∪ ctArea p ({b,d,a} : Set I)
        from Or.inl hnew)
    have hmemU : U ∈ insert ({a,b,c} : Set I) (insert {a,c,d} T) := by simp [hU]
    rcases hold with hleft | hright
    · have h : x ∈ ctArea p ({a,b,c} : Set I) ∩ ctArea p U := ⟨hleft,hother⟩
      rw [hm.2.2.2.2 _ (by simp) _ hmemU] at h
      exact transfer b c d hab hbc hac.symm cross missing hnew h
    · have h : x ∈ ctArea p ({a,c,d} : Set I) ∩ ctArea p U := ⟨hright,hother⟩
      rw [hm.2.2.2.2 _ (by simp) _ hmemU, triangle_swap_last a c d] at h
      have cross' : (openSegment ℝ (p a) (p c) ∩ openSegment ℝ (p d) (p b)).Nonempty := by
        rw [openSegment_symm ℝ (p d)]
        exact cross
      have he : ({d,c,b} : Set I) = {b,c,d} :=
        (triangle_rotate d c b).trans ((triangle_rotate c b d).trans (triangle_swap_last b d c))
      rw [← he] at hnew ⊢
      exact transfer d c b had hcd.symm hac.symm cross' missing hnew h
  · exact subset_inter (area_mono inter_subset_left) (area_mono inter_subset_right)

end CompatibleTriangulations
