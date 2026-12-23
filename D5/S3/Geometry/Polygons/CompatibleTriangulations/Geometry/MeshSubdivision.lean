/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshSubdivision
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh subdivision for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SubdivisionUnchanged

namespace CompatibleTriangulations

open Set

/-- The mesh invariant during insertion, when only the vertices in V have been used. -/
def ctPartialMesh {I : Type} (p : I → CTPoint) (R : Set CTPoint)
    (V : Set I) (T : Set (Set I)) : Prop :=
  (∀ S ∈ T, ∃ a b c, S = {a,b,c} ∧ ctDet (p a) (p b) (p c) ≠ 0) ∧
  (∀ i, i ∈ V ↔ ∃ S ∈ T, i ∈ S) ∧
  (∀ x, x ∈ R ↔ ∃ S ∈ T, x ∈ ctArea p S) ∧
  ∀ S ∈ T, ∀ U ∈ T, ctArea p S ∩ ctArea p U = ctArea p (S ∩ U)

theorem ctMesh_of_ctPartialMesh {I : Type} {p : I → CTPoint} {R : Set CTPoint}
    {T : Set (Set I)} (hp : Function.Injective p) (h : ctPartialMesh p R univ T) :
    ctMesh p R T :=
  ⟨hp, h.1, fun i => (h.2.1 i).mp (mem_univ _), h.2.2.1, h.2.2.2⟩

private theorem face_ncard {I : Type} {p : I → CTPoint} {a b c : I}
    (h : ctDet (p a) (p b) (p c) ≠ 0) : ({a,b,c} : Set I).ncard = 3 := by
  have hab : a ≠ b := by
    rintro rfl
    exact h (by simp [ctDet])
  have hac : a ≠ c := by
    rintro rfl
    exact h (by simp [ctDet])
  have hbc : b ≠ c := by
    rintro rfl
    exact h (by unfold ctDet; ring)
  rw [ncard_insert_of_notMem (by simpa using And.intro hab hac), ncard_pair hbc]

private theorem cyclic_face {I : Type} (a b c : I) :
    ({a,b,c} : Set I) = {b,c,a} := by
  ext i
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem adjacent_subdivision {I : Type} {p : I → CTPoint} {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (h : ctDet (p a) (p b) (p c) ≠ 0)
    (u v w : ℝ) (hu : 0 < u) (hw : 0 < w)
    (hs : u + v + w = 1) (he : u • p a + v • p b + w • p c = p d) :
    ctArea p ({a,b,d} : Set I) ∩ ctArea p {b,c,d} = ctArea p ({a,b,d} ∩ {b,c,d}) := by
  have labels : ({a,b,d} : Set I) ∩ {b,c,d} = {b,d} := by
    ext i
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hb | hc | hd⟩ <;> first
      | exact (hab hb).elim
      | exact (hac hc).elim
      | exact (had hd).elim
      | exact Or.inl rfl
      | exact Or.inr rfl
    · tauto
  rw [labels, ctArea_face_triangle, ctArea_face_triangle,
    subdivision_pair_intersection _ _ _ _ u v w hu hw hs he h,
    ctArea, image_insert_eq, image_singleton, convexHull_pair]

private theorem symmetric_face_contact {I : Type} {p : I → CTPoint} {S U : Set I}
    (h : ctArea p S ∩ ctArea p U = ctArea p (S ∩ U)) :
    ctArea p U ∩ ctArea p S = ctArea p (U ∩ S) := by
  simpa only [inter_comm] using h

theorem ctPartialMesh_subdivide {I : Type} {p : I → CTPoint} {R : Set CTPoint}
    {V : Set I} {T : Set (Set I)} (hp : ctGeneral p)
    {a b c d : I} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hd : d ∉ V) (hold : ctPartialMesh p R V (insert ({a,b,c} : Set I) T))
    (hT : ({a,b,c} : Set I) ∉ T)
    (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hs : u + v + w = 1) (he : u • p a + v • p b + w • p c = p d) :
    ctPartialMesh p R (insert d V)
      (insert ({a,b,d} : Set I) (insert {b,c,d} (insert {c,a,d} T))) := by
  have hA : ({a,b,c} : Set I) ∈ insert ({a,b,c} : Set I) T := mem_insert _ _
  have hd' (i : I) (hi : i ∈ ({a,b,c} : Set I)) : i ≠ d :=
    fun e => hd (e ▸ (hold.2.1 i).mpr ⟨_,hA,hi⟩)
  have had := hd' a (by simp)
  have hbd := hd' b (by simp)
  have hcd := hd' c (by simp)
  have habc := hp.2 _ _ _ hab hbc hca
  have hbca := hp.2 _ _ _ hbc hca hab
  have hcab := hp.2 _ _ _ hca hab hbc
  have hs' : v + w + u = 1 := by linarith
  have hs'' : w + u + v = 1 := by linarith
  have he' : v • p b + w • p c + u • p a = p d := by
    linear_combination (norm := module) he
  have he'' : w • p c + u • p a + v • p b = p d := by
    linear_combination (norm := module) he
  have hsplit : ctArea p ({a,b,c} : Set I) =
      ctArea p {a,b,d} ∪ ctArea p {b,c,d} ∪ ctArea p {c,a,d} := by
    simpa only [ctArea_face_triangle] using
      triangle_subdivide (p a) (p b) (p c) (p d) u v w hu hv hw hs he
  have hinside : p d ∈ ctArea p ({a,b,c} : Set I) := by
    rw [ctArea_face_triangle]
    exact (inTriangle_iff_barycentric _ _ _ _).mpr ⟨u,v,w,hu.le,hv.le,hw.le,hs,he⟩
  have hskip (U : Set I) (hU : U ∈ T) :
      d ∉ U ∧ ¬ ({a,b,c} : Set I) ⊆ U := by
    have hU' : U ∈ insert ({a,b,c} : Set I) T := mem_insert_of_mem _ hU
    constructor
    · exact fun h => hd ((hold.2.1 d).mpr ⟨U,hU',h⟩)
    · intro hsub
      obtain ⟨x,y,z,rfl,hxyz⟩ := hold.1 U hU'
      have heq := eq_of_subset_of_ncard_le hsub
        (by rw [face_ncard hxyz,face_ncard habc])
      exact hT (heq.symm ▸ hU)
  have hcontact (S U : Set I)
      (hS : S = {a,b,d} ∨ S = {b,c,d} ∨ S = {c,a,d}) (hU : U ∈ T) :
      ctArea p S ∩ ctArea p U = ctArea p (S ∩ U) := by
    obtain ⟨hdU,hnU⟩ := hskip U hU
    have hOld := hold.2.2.2 _ hA U (mem_insert_of_mem _ hU)
    rcases hS with rfl | rfl | rfl
    · exact subdivision_unchanged_intersection hp.1 habc hbc hca hdU hnU hOld
        u v w hu hv hs he hinside
    · have eq := cyclic_face a b c
      rw [eq] at hnU hOld hinside
      exact subdivision_unchanged_intersection hp.1 hbca hca hab hdU hnU hOld
        v w u hv hw hs' he' hinside
    · have eq := (cyclic_face a b c).trans (cyclic_face b c a)
      rw [eq] at hnU hOld hinside
      exact subdivision_unchanged_intersection hp.1 hcab hab hbc hdU hnU hOld
        w u v hw hu hs'' he'' hinside
  have h12 := adjacent_subdivision hab hca.symm had habc u v w hu hw hs he
  have h23 := adjacent_subdivision hbc hab.symm hbd hbca v w u hv hu hs' he'
  have h31 := adjacent_subdivision hca hbc.symm hcd hcab w u v hw hv hs'' he''
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases (show S = {a,b,d} ∨ S = {b,c,d} ∨ S = {c,a,d} ∨ S ∈ T by
      simpa only [mem_insert_iff] using hS) with rfl | rfl | rfl | hST
    · exact ⟨a,b,d,rfl,hp.2 _ _ _ hab hbd had.symm⟩
    · exact ⟨b,c,d,rfl,hp.2 _ _ _ hbc hcd hbd.symm⟩
    · exact ⟨c,a,d,rfl,hp.2 _ _ _ hca had hcd.symm⟩
    · exact hold.1 S (mem_insert_of_mem _ hST)
  · intro i
    have unpack (F : Set I) (W : Set (Set I)) :
        (∃ S ∈ insert F W, i ∈ S) ↔ i ∈ F ∨ ∃ S ∈ W, i ∈ S := by
      simp only [mem_insert_iff, or_and_right, exists_or, exists_eq_left]
    rw [mem_insert_iff, hold.2.1 i]
    rw [unpack {a,b,c} T, unpack {a,b,d} _, unpack {b,c,d} _, unpack {c,a,d} T]
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · intro x
    have unpack (F : Set I) (W : Set (Set I)) :
        (∃ S ∈ insert F W, x ∈ ctArea p S) ↔ x ∈ ctArea p F ∨ ∃ S ∈ W, x ∈ ctArea p S := by
      simp only [mem_insert_iff, or_and_right, exists_or, exists_eq_left]
    rw [hold.2.2.1 x]
    simp only [unpack, hsplit, mem_union]
    tauto
  · intro S hS U hU
    have refine_membership (W : Set I) :
        W ∈ insert ({a,b,d} : Set I) (insert {b,c,d} (insert {c,a,d} T)) →
          (W = {a,b,d} ∨ W = {b,c,d} ∨ W = {c,a,d}) ∨ W ∈ T := by
      simp only [mem_insert_iff]
      tauto
    rcases refine_membership S hS with hS | hS
    · rcases refine_membership U hU with hU | hU
      · rcases hS with rfl | rfl | rfl <;> rcases hU with rfl | rfl | rfl
        all_goals first | simp only [inter_self] | exact h12 | exact h23 | exact h31 |
          exact symmetric_face_contact h12 | exact symmetric_face_contact h23 |
          exact symmetric_face_contact h31
      · exact hcontact S U hS hU
    · rcases refine_membership U hU with hU | hU
      · exact symmetric_face_contact (hcontact U S hU hS)
      · exact hold.2.2.2 S (mem_insert_of_mem _ hS) U (mem_insert_of_mem _ hU)

end CompatibleTriangulations
