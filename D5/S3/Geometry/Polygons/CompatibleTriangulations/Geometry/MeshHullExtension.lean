/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshHullExtension
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh hull extension for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.HullExtension

namespace CompatibleTriangulations

open Set

private theorem det_base_reverse (a b z : CTPoint) :
    ctDet b a z = -ctDet a b z := by unfold ctDet; ring

private theorem det_base_right (a b : CTPoint) :
    ctDet a b b = 0 := by unfold ctDet; ring

private theorem single_ear_contact {I : Type} {p : I → CTPoint} {V U : Set I}
    (hp : ctGeneral p) {a b d : I} (hab : a ≠ b)
    (hd : ctDet (p a) (p b) (p d) < 0)
    (hOld : ∀ i ∈ V, 0 ≤ ctDet (p a) (p b) (p i)) (hU : U ⊆ V) :
    ctArea p U ∩ ctArea p ({a,b,d} : Set I) = ctArea p (U ∩ {a,b,d}) := by
  have held : ∀ x ∈ p '' U, 0 ≤ ctDet (p a) (p b) x := by
    rintro _ ⟨i,hi,rfl⟩
    exact hOld i (hU hi)
  have outward : ∀ i ∈ ({a,b,d} : Set I), 0 ≤ ctDet (p b) (p a) (p i) := by
    intro i hi
    simp only [mem_insert_iff,mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl
    · rw [det_base_right]
    · simp [ctDet]
    · rw [det_base_reverse]
      exact neg_nonneg.mpr hd.le
  apply Subset.antisymm
  · rintro x ⟨hx,hy⟩
    have hxnonneg := ctArea_nonnegative_halfplane p U (p a) (p b)
      (fun i hi => hOld i (hU hi)) x hx
    have hynonneg := ctArea_nonnegative_halfplane p {a,b,d} (p b) (p a) outward x hy
    rw [det_base_reverse] at hynonneg
    have hzero : ctDet (p a) (p b) x = 0 := by linarith
    have cut : x ∈ convexHull ℝ (p '' U ∩ {y | ctDet (p a) (p b) y = 0}) := by
      rw [← convexHull_inter_determinant_line _ _ _ held]
      exact ⟨hx,hzero⟩
    apply convexHull_mono _ cut
    rintro _ ⟨⟨i,hi,rfl⟩,hz⟩
    refine ⟨i,⟨hi,?_⟩,rfl⟩
    by_cases hia : i = a
    · simp [hia]
    by_cases hib : i = b
    · simp [hib]
    exact (hp.2 a b i hab (fun e => hib e.symm) hia hz).elim
  · exact subset_inter (convexHull_mono (image_mono inter_subset_left))
      (convexHull_mono (image_mono inter_subset_right))

theorem ctPartialMesh_add_hull_triangle {I : Type} {p : I → CTPoint}
    {V : Set I} {T : Set (Set I)} (hp : ctGeneral p)
    {a b d : I} (hab : a ≠ b) (ha : a ∈ V) (hb : b ∈ V)
    (hd : ctDet (p a) (p b) (p d) < 0)
    (hOld : ∀ i ∈ V, 0 ≤ ctDet (p a) (p b) (p i))
    (hLeft : ∀ i ∈ V, ctDet (p d) (p a) (p i) ≤ 0)
    (hRight : ∀ i ∈ V, ctDet (p b) (p d) (p i) ≤ 0)
    (hold : ctPartialMesh p (ctArea p V) V T) :
    ctPartialMesh p (ctArea p (insert d V)) (insert d V) (insert ({a,b,d} : Set I) T) := by
  have hcontact (U : Set I) (hU : U ∈ T) :
      ctArea p U ∩ ctArea p ({a,b,d} : Set I) = ctArea p (U ∩ {a,b,d}) := by
    apply single_ear_contact hp hab hd hOld
    intro i hi
    exact (hold.2.1 i).mpr ⟨U,hU,hi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases mem_insert_iff.mp hS with rfl | hS
    · exact ⟨a,b,d,rfl,hd.ne⟩
    · exact hold.1 _ hS
  · intro i
    constructor
    · intro hi
      rcases mem_insert_iff.mp hi with rfl | hi
      · exact ⟨_,mem_insert _ _,by simp⟩
      · obtain ⟨S,hS,hi⟩ := (hold.2.1 i).mp hi
        exact ⟨S,mem_insert_of_mem _ hS,hi⟩
    · rintro ⟨S,hS,hi⟩
      rcases mem_insert_iff.mp hS with rfl | hS
      · simp only [mem_insert_iff,mem_singleton_iff] at hi ⊢
        rcases hi with rfl | rfl | rfl <;> tauto
      · exact mem_insert_of_mem _ ((hold.2.1 i).mpr ⟨S,hS,hi⟩)
  · intro x
    rw [hull_add_triangle p ha hb hd hOld hLeft hRight,mem_union,hold.2.2.1 x]
    simp only [mem_insert_iff,or_and_right,exists_or,exists_eq_left]
    exact or_comm
  · intro S hS U hU
    rcases mem_insert_iff.mp hS with rfl | hS <;>
      rcases mem_insert_iff.mp hU with rfl | hU
    · simp only [inter_self]
    · simpa only [inter_comm] using hcontact U hU
    · exact hcontact S hS
    · exact hold.2.2.2 S hS U hU

end CompatibleTriangulations
