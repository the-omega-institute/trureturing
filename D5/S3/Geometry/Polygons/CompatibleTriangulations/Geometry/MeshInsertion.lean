/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshInsertion
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh insertion for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshSubdivision

namespace CompatibleTriangulations

open Set

theorem ctPartialMesh_single {I : Type} {p : I → CTPoint} {a b c : I}
    (h : ctDet (p a) (p b) (p c) ≠ 0) :
    ctPartialMesh p (ctArea p ({a,b,c} : Set I)) {a,b,c} {{a,b,c}} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [mem_singleton_iff] at hS
    exact ⟨a,b,c,hS,h⟩
  · intro i
    simp only [mem_singleton_iff, exists_eq_left]
  · intro x
    simp only [mem_singleton_iff, exists_eq_left]
  · intro S hS U hU
    simp only [mem_singleton_iff] at hS hU
    simp only [hS,hU,inter_self]

theorem ctPartialMesh_insert_point {I : Type} {p : I → CTPoint} {R : Set CTPoint}
    {V : Set I} {T : Set (Set I)} (hp : ctGeneral p)
    (hold : ctPartialMesh p R V T) {d : I} (hd : d ∉ V) (hmem : p d ∈ R) :
    ∃ T', ctPartialMesh p R (insert d V) T' := by
  classical
  obtain ⟨S,hS,hdS⟩ := (hold.2.2.1 _).mp hmem
  obtain ⟨a,b,c,rfl,hdet⟩ := hold.1 S hS
  have hab : a ≠ b := by
    rintro rfl
    exact hdet (by simp [ctDet])
  have hbc : b ≠ c := by
    rintro rfl
    exact hdet (by unfold ctDet; ring)
  have hca : c ≠ a := by
    rintro rfl
    exact hdet (by simp [ctDet])
  have hdi (i : I) (hi : i ∈ ({a,b,c} : Set I)) : d ≠ i :=
    fun e => hd (e.symm ▸ (hold.2.1 i).mpr ⟨_,hS,hi⟩)
  have hda := hdi a (by simp)
  have hdb := hdi b (by simp)
  have hdc := hdi c (by simp)
  rw [ctArea_face_triangle] at hdS
  obtain ⟨u,v,w,hu,hv,hw,hs,he⟩ := (inTriangle_iff_barycentric _ _ _ _).mp hdS
  obtain ⟨hdab,hdbc,hdca⟩ := det_subdivision _ _ _ _ u v w hs he
  have positive (t s y : ℝ) (ht : 0 ≤ t) (hy : y ≠ 0) (h : y = t*s) : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    rintro rfl
    exact hy (by simp at h; exact h)
  have hu' := positive u _ _ hu (hp.2 _ _ _ hbc hdc.symm hdb) hdbc
  have hv' := positive v _ _ hv (hp.2 _ _ _ hca hda.symm hdc) hdca
  have hw' := positive w _ _ hw (hp.2 _ _ _ hab hdb.symm hda) hdab
  have hrestore : insert ({a,b,c} : Set I) (T \ {{a,b,c}}) = T := by
    ext U
    constructor
    · intro hU
      rcases mem_insert_iff.mp hU with rfl | hU
      · exact hS
      · exact hU.1
    · intro hU
      by_cases heq : U = {a,b,c}
      · exact mem_insert_iff.mpr (Or.inl heq)
      · exact mem_insert_iff.mpr (Or.inr ⟨hU,heq⟩)
  refine ⟨_, ctPartialMesh_subdivide hp hab hbc hca hd (hrestore ▸ hold) ?_
    u v w hu' hv' hw' hs he⟩
  exact fun h => h.2 (mem_singleton _)

theorem ctPartialMesh_fill {I : Type} {p : I → CTPoint} {R : Set CTPoint}
    (hp : ctGeneral p) {V : Set I} {T : Set (Set I)}
    (hold : ctPartialMesh p R V T) (D : Finset I)
    (hD : ∀ d ∈ D, p d ∈ R) :
    ∃ T', ctPartialMesh p R (↑D ∪ V) T' := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      exact ⟨T, by simpa only [Finset.coe_empty,empty_union] using hold⟩
  | @insert d D _ ih =>
      obtain ⟨T',hT'⟩ := ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
      have region : p d ∈ R := hD d (Finset.mem_insert_self d D)
      rw [Finset.coe_insert, insert_union]
      by_cases hd : d ∈ (↑D ∪ V : Set I)
      · rw [insert_eq_of_mem hd]
        exact ⟨T',hT'⟩
      · exact ctPartialMesh_insert_point hp hT' hd region

theorem ctMesh_of_partial_hull {I : Type} [Fintype I] {p : I → CTPoint}
    (hp : ctGeneral p) {V : Set I} {T : Set (Set I)}
    (h : ctPartialMesh p (convexHull ℝ (range p)) V T) :
    ∃ T', ctMesh p (convexHull ℝ (range p)) T' := by
  classical
  obtain ⟨T', hT'⟩ := ctPartialMesh_fill hp h Finset.univ
    (fun i _ => subset_convexHull _ _ (mem_range_self i))
  exact ⟨T', ctMesh_of_ctPartialMesh hp.1 (by simpa only [Finset.coe_univ, univ_union] using hT')⟩

end CompatibleTriangulations
