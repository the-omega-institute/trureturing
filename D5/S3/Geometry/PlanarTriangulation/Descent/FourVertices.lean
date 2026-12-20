/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/FourVertices
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal four vertices lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.BendCircuit

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

theorem two_triangles_as_omissions {A B : Set Point}
    (hcA : A.ncard = 3) (hcB : B.ncard = 3) (hX : (A ∩ B).ncard = 2) :
    ∃ p : Fin 4 → Point, Function.Injective p ∧ range p = A ∪ B ∧
      A = range p \ {p 0} ∧ B = range p \ {p 1} := by
  have hAf : A.Finite := finite_of_ncard_pos (by omega)
  have hBf : B.Finite := finite_of_ncard_pos (by omega)
  obtain ⟨c,d,hcd,hcdEq⟩ := ncard_eq_two.mp hX
  have hBA : (B \ A).ncard = 1 := by
    have he := ncard_inter_add_ncard_sdiff_eq_ncard B A hBf
    rw [inter_comm B A,hX,hcB] at he
    omega
  have hAB : (A \ B).ncard = 1 := by
    have he := ncard_inter_add_ncard_sdiff_eq_ncard A B hAf
    rw [hX,hcA] at he
    omega
  obtain ⟨a,ha⟩ := ncard_eq_one.mp hBA
  obtain ⟨b,hb⟩ := ncard_eq_one.mp hAB
  have haa : a ∈ B \ A := by rw [ha]; rfl
  have hbb : b ∈ A \ B := by rw [hb]; rfl
  have hcc : c ∈ A ∩ B := by rw [hcdEq]; exact Or.inl rfl
  have hdd : d ∈ A ∩ B := by rw [hcdEq]; exact Or.inr rfl
  let p : Fin 4 → Point := ![a,b,c,d]
  have hab : a ≠ b := fun h => haa.2 (h.symm ▸ hbb.1)
  have hac : a ≠ c := fun h => haa.2 (h.symm ▸ hcc.1)
  have had : a ≠ d := fun h => haa.2 (h.symm ▸ hdd.1)
  have hbc : b ≠ c := fun h => hbb.2 (h.symm ▸ hcc.2)
  have hbd : b ≠ d := fun h => hbb.2 (h.symm ▸ hdd.2)
  have hp : Function.Injective p := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    all_goals
      first | exact hab he | exact hac he | exact had he | exact hbc he | exact hbd he |
        exact hcd he | exact hab he.symm | exact hac he.symm | exact had he.symm |
        exact hbc he.symm | exact hbd he.symm | exact hcd he.symm
  have hR : range p = {a,b,c,d} := by
    ext z
    simp [p,Matrix.range_cons]
    tauto
  have hRp : range p = A ∪ B := by
    have hAparts : A = (A \ B) ∪ (A ∩ B) := by rw [Set.sdiff_union_inter]
    have hBparts : B = (B \ A) ∪ (A ∩ B) := by rw [inter_comm A B, Set.sdiff_union_inter]
    have hAset : A = {b} ∪ {c,d} := hAparts.trans (by rw [hb, hcdEq])
    have hBset : B = {a} ∪ {c,d} := hBparts.trans (by rw [ha, hcdEq])
    rw [hR, hAset, hBset]
    ext x
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  refine ⟨p,hp,hRp,?_,?_⟩
  · change A = range p \ {a}
    rw [hR]
    have he : A = (A \ B) ∪ (A ∩ B) := by rw [Set.sdiff_union_inter]
    rw [he,hb,hcdEq]
    ext x
    simp only [Set.singleton_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_sdiff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl),hab.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)),hac.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)),had.symm⟩
    · rintro ⟨rfl | hb | hc | hd,hn⟩
      · exact (hn rfl).elim
      · exact Or.inl hb
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hd)
  · change B = range p \ {b}
    rw [hR]
    have he : B = (B \ A) ∪ (A ∩ B) := by rw [inter_comm A B,Set.sdiff_union_inter]
    rw [he,ha,hcdEq]
    ext x
    simp only [Set.singleton_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_sdiff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl,hab⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)),hbc.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)),hbd.symm⟩
    · rintro ⟨ha | rfl | hc | hd,hn⟩
      · exact Or.inl ha
      · exact (hn rfl).elim
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hd)

end D5.S3.Geometry.PlanarTriangulation
