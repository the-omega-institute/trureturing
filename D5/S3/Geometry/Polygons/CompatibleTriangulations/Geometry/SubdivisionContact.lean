/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/SubdivisionContact
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Subdivision contact for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SubdivisionPair

namespace CompatibleTriangulations

open Set

private theorem area_subset {I : Type} {p : I → CTPoint} {S T : Set I}
    (h : S ⊆ T) : ctArea p S ⊆ ctArea p T := convexHull_mono (image_mono h)

private theorem area_pair {I : Type} (p : I → CTPoint) (a b : I) :
    ctArea p ({a,b} : Set I) = segment ℝ (p a) (p b) := by
  rw [ctArea, image_insert_eq, image_singleton, convexHull_pair]

private theorem area_vertex_mem_pair {I : Type} {p : I → CTPoint}
    (hp : Function.Injective p) {a b : I} (hab : a ≠ b)
    {W : Set I} (hW : W ⊆ {a,b}) (hx : p b ∈ ctArea p W) : b ∈ W := by
  by_contra hbn
  have hsingle : W ⊆ {a} := by
    intro i hi
    rcases (show i = a ∨ i = b by simpa only [mem_insert_iff,mem_singleton_iff] using hW hi) with e | e
    · exact e
    · exact (hbn (e ▸ hi)).elim
  have hx' := area_subset hsingle hx
  rw [ctArea,image_singleton,convexHull_singleton] at hx'
  exact hab (hp (mem_singleton_iff.mp hx').symm)

theorem subdivision_external_cut {I : Type} {p : I → CTPoint} (hp : Function.Injective p)
    {a b c d : I} (hbc : c ≠ b)
    (nonzero : ctDet (p c) (p b) (p a) ≠ 0)
    (hside : ∃ t : ℝ, 0 < t ∧ ctDet (p c) (p b) (p d) = t * ctDet (p c) (p b) (p a))
    {S : Set I} (hS : S ⊆ {c,b}) :
    ctArea p ({a,b,d} : Set I) ∩ ctArea p S = ctArea p ({b} ∩ S) := by
  have reorder : ({a,b,d} : Set I) = {b,a,d} := by
    ext
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have start : ctDet (p c) (p b) (p c) = 0 := by simp [ctDet]
  have finish : ctDet (p c) (p b) (p b) = 0 := by unfold ctDet; ring
  have negate (z : CTPoint) : ctDet (p b) (p c) z = -ctDet (p c) (p b) z := by
    unfold ctDet
    ring
  obtain ⟨t,ht,he⟩ := hside
  have hcut : ctArea p ({a,b,d} : Set I) ∩ segment ℝ (p c) (p b) = {p b} := by
    rw [reorder, ctArea_face_triangle]
    rcases lt_or_gt_of_ne nonzero with hl | hl
    · exact triangle_meets_external_base_only_at_vertex _ _ _ _ (p b) (p c)
        (by rw [negate,start,neg_zero]) (by rw [negate,finish,neg_zero])
        (by rwa [negate,neg_pos]) (by rw [negate,he,neg_pos]; exact mul_neg_of_pos_of_neg ht hl)
    · exact triangle_meets_external_base_only_at_vertex _ _ _ _ (p c) (p b)
        start finish hl (he ▸ mul_pos ht hl)
  apply Subset.antisymm
  · rintro x ⟨hx,hy⟩
    have hy' : x ∈ segment ℝ (p c) (p b) := by
      rw [← area_pair p c b]
      exact area_subset hS hy
    have hm : x ∈ ctArea p ({a,b,d} : Set I) ∩ segment ℝ (p c) (p b) := ⟨hx,hy'⟩
    rw [hcut] at hm
    have heq := mem_singleton_iff.mp hm
    rw [heq] at hy ⊢
    have hb := area_vertex_mem_pair hp hbc hS hy
    exact subset_convexHull _ _ ⟨b, ⟨rfl,hb⟩, rfl⟩
  · exact subset_inter (area_subset (by rintro x ⟨rfl,_⟩; simp))
      (area_subset inter_subset_right)

end CompatibleTriangulations
