/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/SubdivisionUnchanged
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Subdivision unchanged for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SubdivisionContact

namespace CompatibleTriangulations

open Set

private theorem area_mono {I : Type} {p : I → CTPoint} {S T : Set I}
    (h : S ⊆ T) : ctArea p S ⊆ ctArea p T :=
  convexHull_mono (image_mono h)

private theorem det_reverse_base (a b x : CTPoint) : ctDet b a x = -ctDet a b x := by
  unfold ctDet
  ring

theorem subdivision_unchanged_intersection {I : Type} {p : I → CTPoint}
    (hp : Function.Injective p) {a b c d : I} {U : Set I}
    (hne : ctDet (p a) (p b) (p c) ≠ 0)
    (hbc : b ≠ c) (hca : c ≠ a)
    (hd : d ∉ U) (hU : ¬ ({a,b,c} : Set I) ⊆ U)
    (hold : ctArea p ({a,b,c} : Set I) ∩ ctArea p U = ctArea p ({a,b,c} ∩ U))
    (u v w : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hs : u + v + w = 1) (he : u • p a + v • p b + w • p c = p d)
    (hinside : p d ∈ ctArea p ({a,b,c} : Set I)) :
    ctArea p ({a,b,d} : Set I) ∩ ctArea p U = ctArea p ({a,b,d} ∩ U) := by
  have hsmall : ctArea p ({a,b,d} : Set I) ⊆ ctArea p ({a,b,c} : Set I) := by
    apply convexHull_min _ (convex_convexHull _ _)
    rintro _ ⟨i, hi, rfl⟩
    rcases (show i = a ∨ i = b ∨ i = d by simpa using hi) with rfl | rfl | rfl
    · exact subset_convexHull _ _ ⟨i, by simp, rfl⟩
    · exact subset_convexHull _ _ ⟨i, by simp, rfl⟩
    · exact hinside
  have reduce :
      ctArea p ({a,b,d} : Set I) ∩ ctArea p U =
        ctArea p ({a,b,d} : Set I) ∩ ctArea p ({a,b,c} ∩ U) := by
    rw [← hold, ← inter_assoc, inter_eq_left.mpr hsmall]
  by_cases hc : c ∈ U
  · obtain ⟨_,hbd,hcd⟩ := det_subdivision (p a) (p b) (p c) (p d) u v w hs he
    by_cases ha : a ∈ U
    · have hb : b ∉ U := by
        intro hb
        apply hU
        intro i hi
        rcases (show i = a ∨ i = b ∨ i = c by simpa using hi) with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      have hsupport : ({a,b,c} : Set I) ∩ U ⊆ {c,a} := by
        intro i hi
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hi ⊢
        rcases hi with ⟨rfl | rfl | rfl, h⟩
        · exact Or.inr rfl
        · exact (hb h).elim
        · exact Or.inl rfl
      have horder : ({a,b,d} : Set I) = {b,a,d} := by
        ext i
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      have hn : ctDet (p c) (p a) (p b) = ctDet (p a) (p b) (p c) :=
        (ctDet_pos_cyclic (p b) (p c) (p a)).trans
          (ctDet_pos_cyclic (p a) (p b) (p c))
      have hcut := subdivision_external_cut hp hca (hn ▸ hne)
        ⟨v,hv,by rw [hn,hcd]⟩ hsupport (d := d)
      have hlabels : ({a} : Set I) ∩ ({a,b,c} ∩ U) = {a,b,d} ∩ U := by
        ext i
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨rfl,_,hi⟩
          exact ⟨Or.inl rfl,hi⟩
        · rintro ⟨rfl | rfl | rfl, hi⟩
          · exact ⟨rfl,Or.inl rfl,hi⟩
          · exact (hb hi).elim
          · exact (hd hi).elim
      rw [reduce, horder, hcut, hlabels, ← horder]
    · have hsupport : ({a,b,c} : Set I) ∩ U ⊆ {c,b} := by
        intro i hi
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hi ⊢
        rcases hi with ⟨rfl | rfl | rfl, h⟩
        · exact (ha h).elim
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hn : ctDet (p c) (p b) (p a) = -ctDet (p a) (p b) (p c) :=
        (det_reverse_base (p b) (p c) (p a)).trans
          (congrArg Neg.neg (ctDet_pos_cyclic (p a) (p b) (p c)))
      have hcut := subdivision_external_cut hp hbc.symm (by rw [hn]; exact neg_ne_zero.mpr hne)
        ⟨u,hu,by rw [det_reverse_base (p b) (p c), hbd, hn, mul_neg]⟩ hsupport (d := d)
      have hlabels : ({b} : Set I) ∩ ({a,b,c} ∩ U) = {a,b,d} ∩ U := by
        ext i
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨rfl,_,hi⟩
          exact ⟨Or.inr (Or.inl rfl),hi⟩
        · rintro ⟨rfl | rfl | rfl, hi⟩
          · exact (ha hi).elim
          · exact ⟨rfl,Or.inr (Or.inl rfl),hi⟩
          · exact (hd hi).elim
      rw [reduce, hcut, hlabels]
  · have hlabels : ({a,b,c} : Set I) ∩ U = {a,b,d} ∩ U := by
      ext i
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hi⟩
        · exact ⟨Or.inl rfl,hi⟩
        · exact ⟨Or.inr (Or.inl rfl),hi⟩
        · exact (hc hi).elim
      · rintro ⟨rfl | rfl | rfl, hi⟩
        · exact ⟨Or.inl rfl,hi⟩
        · exact ⟨Or.inr (Or.inl rfl),hi⟩
        · exact (hd hi).elim
    rw [reduce, hlabels, inter_eq_right.mpr (area_mono inter_subset_left)]

end CompatibleTriangulations
