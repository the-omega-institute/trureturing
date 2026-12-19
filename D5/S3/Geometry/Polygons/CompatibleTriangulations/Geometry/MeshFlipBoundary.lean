/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshFlipBoundary
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh flip boundary for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshThirdFace

namespace CompatibleTriangulations

open Set

private theorem determinant_along_open_segment (a b x : CTPoint)
    (hx : x ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ReflexivityWalk.betweenPoint a b t = x :=
  (ReflexivityWalk.mem_segment_iff_between a b x).mp hx

private theorem det_zero_left (a b : CTPoint) : ctDet a b a = 0 := by simp [ctDet]

private theorem det_zero_right (a b : CTPoint) : ctDet a b b = 0 := by
  unfold ctDet
  ring

theorem same_side_of_crossing_diagonals (a b c d : CTPoint)
    (h : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ctDet a b c = r * ctDet a b d := by
  obtain ⟨x,hxac,hxbd⟩ := h
  obtain ⟨t,ht,_,he⟩ := determinant_along_open_segment a c x hxac
  obtain ⟨u,hu,_,hf⟩ := determinant_along_open_segment b d x hxbd
  refine ⟨u/t, div_pos hu ht, ?_⟩
  have hdet := congrArg (ReflexivityWalk.turn66 a b) (he.trans hf.symm)
  rw [ReflexivityWalk.turn_between, ReflexivityWalk.turn_between] at hdet
  change (1-t)*ctDet a b a+t*ctDet a b c = (1-u)*ctDet a b b+u*ctDet a b d at hdet
  rw [det_zero_left, det_zero_right, mul_zero, mul_zero, zero_add, zero_add] at hdet
  field_simp [ht.ne']
  linarith

theorem unchanged_face_omits_diagonal {I : Type} {p : I → CTPoint} {R : Set CTPoint}
    {T : Set (Set I)} (hp : ctGeneral p) {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hm : ctMesh p R (insert ({a,b,c} : Set I) (insert {a,c,d} T)))
    {U : Set I} (hU : U ∈ T) (hU₁ : U ≠ {a,b,c}) (hU₂ : U ≠ {a,c,d}) :
    ¬ (a ∈ U ∧ c ∈ U) := by
  intro he
  obtain ⟨x,y,z,hU',hn⟩ := hm.2.1 U (by simp [hU])
  have hxa : a = x ∨ a = y ∨ a = z := by simpa only [hU',mem_insert_iff,mem_singleton_iff] using he.1
  have hxc : c = x ∨ c = y ∨ c = z := by simpa only [hU',mem_insert_iff,mem_singleton_iff] using he.2
  have hex : ∃ j, U = {a,c,j} := by
    rcases hxa with rfl | rfl | rfl <;> rcases hxc with rfl | rfl | rfl
    all_goals
      first
      | exact (hac rfl).elim
      | refine ⟨x, hU'.trans ?_⟩
        ext
        simp only [mem_insert_iff,mem_singleton_iff]
        tauto
      | refine ⟨y, hU'.trans ?_⟩
        ext
        simp only [mem_insert_iff,mem_singleton_iff]
        tauto
      | exact ⟨z, hU'⟩
      | refine ⟨z, hU'.trans ?_⟩
        ext
        simp only [mem_insert_iff,mem_singleton_iff]
        tauto
  obtain ⟨j,hj⟩ := hex
  have hjb : j ≠ b := by
    rintro rfl
    apply hU₁
    rw [hj]
    ext
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have hjd : j ≠ d := by
    rintro rfl
    exact hU₂ hj
  have no_two (i k : I) (heq : U = {i,k}) : False := by
    have range (r : I) (hr : r ∈ ({x,y,z} : Set I)) : r = i ∨ r = k := by
      have hr' : r ∈ U := hU'.symm ▸ hr
      simpa only [heq, mem_insert_iff, mem_singleton_iff] using hr'
    have hx := range x (by simp)
    have hy := range y (by simp)
    have hz := range z (by simp)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    all_goals apply hn; unfold ctDet; ring
  have hja : j ≠ a := by
    intro heq
    apply no_two a c
    rw [hj, heq]
    ext
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have hjc : j ≠ c := by
    intro heq
    apply no_two a c
    rw [hj, heq]
    ext
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have firstFace : ({a,c,b} : Set I) ∈ insert ({a,b,c} : Set I) (insert {a,c,d} T) := by
    left
    ext
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have secondFace : ({a,c,d} : Set I) ∈ insert ({a,b,c} : Set I) (insert {a,c,d} T) := by simp
  have thirdFace : ({a,c,j} : Set I) ∈ insert ({a,b,c} : Set I) (insert {a,c,d} T) :=
    hj ▸ (by simp [hU] : U ∈ insert ({a,b,c} : Set I) (insert {a,c,d} T))
  exact mesh_no_third_face_on_edge hp hm hac hab.symm hbc had.symm hcd.symm hbd
    hja hjc hjb.symm hjd.symm firstFace secondFace thirdFace

end CompatibleTriangulations
