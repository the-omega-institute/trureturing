/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/HullExtension
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Hull extension for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshInsertion
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.TriangleHalfplanes
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SupportingLine

namespace CompatibleTriangulations

open Set

private theorem determinant_swap (a b x : CTPoint) : ctDet b a x = -ctDet a b x := by
  unfold ctDet
  ring

private theorem determinant_segment (a b x y : CTPoint) (s : ℝ) :
    ctDet a b ((1-s) • x + s • y) =
      (1-s) * ctDet a b x + s * ctDet a b y :=
  ReflexivityWalk.turn_between a b x y s

/-- The convex hull gains precisely one triangle when the new point crosses a
supporting edge and the other two triangle edges support the enlarged hull. -/
theorem hull_add_triangle {I : Type} (p : I → CTPoint) {V : Set I}
    {a b d : I} (ha : a ∈ V) (hb : b ∈ V)
    (hd : ctDet (p a) (p b) (p d) < 0)
    (hOld : ∀ i ∈ V, 0 ≤ ctDet (p a) (p b) (p i))
    (hLeft : ∀ i ∈ V, ctDet (p d) (p a) (p i) ≤ 0)
    (hRight : ∀ i ∈ V, ctDet (p b) (p d) (p i) ≤ 0) :
    ctArea p (insert d V) = ctArea p V ∪ ctArea p ({a,b,d} : Set I) := by
  have ha' : p a ∈ ctArea p V := subset_convexHull _ _ ⟨a,ha,rfl⟩
  have hb' : p b ∈ ctArea p V := subset_convexHull _ _ ⟨b,hb,rfl⟩
  have hd' : p d ∈ ctArea p ({a,b,d} : Set I) :=
    subset_convexHull _ _ ⟨d,by simp,rfl⟩
  have nonnegative : ∀ y ∈ ctArea p V, 0 ≤ ctDet (p a) (p b) y :=
    ctArea_nonnegative_halfplane _ _ _ _ hOld
  have left : ∀ y ∈ ctArea p V, ctDet (p d) (p a) y ≤ 0 := by
    intro y hy
    have h := ctArea_nonnegative_halfplane p V (p a) (p d)
      (fun i hi => by rw [determinant_swap (p d) (p a),neg_nonneg]; exact hLeft i hi) y hy
    rwa [determinant_swap (p d) (p a),neg_nonneg] at h
  have right : ∀ y ∈ ctArea p V, ctDet (p b) (p d) y ≤ 0 := by
    intro y hy
    have h := ctArea_nonnegative_halfplane p V (p d) (p b)
      (fun i hi => by rw [determinant_swap (p b) (p d),neg_nonneg]; exact hRight i hi) y hy
    rwa [determinant_swap (p b) (p d),neg_nonneg] at h
  have join (y : CTPoint) (hy : y ∈ ctArea p V) :
      segment ℝ (p d) y ⊆ ctArea p V ∪ ctArea p ({a,b,d} : Set I) := by
    let dy := ctDet (p a) (p b) y
    let dd := ctDet (p a) (p b) (p d)
    have hdy : 0 ≤ dy := nonnegative y hy
    let t := -dd / (dy-dd)
    have hden : 0 < dy-dd := sub_pos.mpr (hd.trans_le hdy)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (neg_nonneg.mpr hd.le) hden.le, (div_le_iff₀ hden).mpr ?_⟩
      linarith
    let z := AffineMap.lineMap (p d) y t
    have htpos : 0 < t := div_pos (neg_pos.mpr hd) hden
    have hzdet : ctDet (p a) (p b) z = 0 := by
      simp only [z, AffineMap.lineMap_apply_module, determinant_segment]
      change (1-t)*dd+t*dy=0
      have hline : t*(dy-dd) = -dd := div_mul_cancel₀ _ hden.ne'
      linarith only [hline]
    have hzLeft : ctDet (p d) (p a) z ≤ 0 := by
      simp only [z, AffineMap.lineMap_apply_module, determinant_segment]
      rw [show ctDet (p d) (p a) (p d) = 0 by simp [ctDet], mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 (left y hy)
    have hzRight : ctDet (p b) (p d) z ≤ 0 := by
      simp only [z, AffineMap.lineMap_apply_module, determinant_segment]
      rw [show ctDet (p b) (p d) (p d) = 0 by unfold ctDet; ring, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 (right y hy)
    have hzTri : z ∈ ctArea p ({a,b,d} : Set I) := by
      rw [ctArea_face_triangle, inTriangle_iff_oriented_sides _ _ _ _ hd.ne]
      exact ⟨(le_div_iff_of_neg hd).mpr (by simpa only [zero_mul] using hzRight),
        (le_div_iff_of_neg hd).mpr (by simpa only [zero_mul] using hzLeft),
        by rw [hzdet,zero_div]⟩
    have hzBase : z ∈ segment ℝ (p a) (p b) := by
      rw [ctArea_face_triangle] at hzTri
      obtain ⟨u,v,w,hu,hv,_,hs,he⟩ := (inTriangle_iff_barycentric _ _ _ _).mp hzTri
      have hz' := (det_subdivision _ _ _ _ u v w hs he).1
      rw [hzdet] at hz'
      have hw : w = 0 := (mul_eq_zero.mp hz'.symm).resolve_right hd.ne
      subst w
      exact ⟨u,v,hu,hv,by simpa only [add_zero] using hs,
        by simpa only [zero_smul,add_zero] using he⟩
    have hzOld : z ∈ ctArea p V := (convex_convexHull _ _).segment_subset ha' hb' hzBase
    have hs₁ : segment ℝ (p d) z ⊆ ctArea p ({a,b,d} : Set I) :=
      (convex_convexHull _ _).segment_subset hd' hzTri
    have hs₂ : segment ℝ z y ⊆ ctArea p V :=
      (convex_convexHull _ _).segment_subset hzOld hy
    intro x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    by_cases hst : s ≤ t
    · right
      apply hs₁
      rw [segment_eq_image_lineMap]
      refine ⟨s/t, ⟨div_nonneg hs.1 htpos.le, (div_le_iff₀ htpos).mpr (by simpa using hst)⟩, ?_⟩
      simp only [z, AffineMap.lineMap_apply_module, smul_add, smul_smul, ← add_assoc, ← add_smul]
      have ha₁ : 1-s/t+s/t*(1-t) = 1-s := by
        field_simp [htpos.ne']; ring
      rw [ha₁, div_mul_cancel₀ _ htpos.ne']
    · left
      apply hs₂
      have ht1 : 0 < 1-t := sub_pos.mpr ((lt_of_not_ge hst).trans_le hs.2)
      rw [segment_eq_image_lineMap]
      refine ⟨(s-t)/(1-t), ⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge hst)) ht1.le,
          (div_le_iff₀ ht1).mpr (by linarith [hs.2])⟩, ?_⟩
      simp only [z, AffineMap.lineMap_apply_module, smul_add, smul_smul, add_assoc, ← add_smul]
      have he₁ : (1 - (s - t) / (1 - t)) * (1 - t) = 1-s := by
        field_simp [ht1.ne']; ring
      have he₂ : (1 - (s - t) / (1 - t)) * t + (s - t) / (1 - t) = s := by
        field_simp [ht1.ne']; ring
      rw [he₁, he₂]
  apply Subset.antisymm
  · intro x hx
    rw [ctArea, image_insert_eq, convexHull_insert (by exact ⟨p a,⟨a,ha,rfl⟩⟩),
      convexJoin_singleton_left, mem_iUnion] at hx
    obtain ⟨y,hy⟩ := hx
    rw [mem_iUnion] at hy
    obtain ⟨hy,hxy⟩ := hy
    exact join y hy hxy
  · exact union_subset (convexHull_mono (image_mono (subset_insert _ _)))
      (convexHull_mono (image_mono (by
        intro i hi
        simp only [mem_insert_iff,mem_singleton_iff] at hi ⊢
        rcases hi with rfl | rfl | rfl
        · exact Or.inr ha
        · exact Or.inr hb
        · exact Or.inl rfl)))

end CompatibleTriangulations
