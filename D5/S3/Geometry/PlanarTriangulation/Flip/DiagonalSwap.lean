/- GID: D5/S3/Geometry/PlanarTriangulation/Flip/DiagonalSwap
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal diagonal swap lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Flip.ReplacePatch

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

private def flipIndex : Fin 4 → Fin 4 := ![2,3,0,1]

private theorem flipIndex_involutive : Function.Involutive flipIndex := by
  intro i
  fin_cases i <;> decide

private theorem omissions_pair {Q : Set Point} (a b : Point) :
    omissions Q {a,b} = {Q \ {a},Q \ {b}} := by
  ext U
  simp only [omissions,mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨e,rfl | rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a,Or.inl rfl,rfl⟩
    · exact ⟨b,Or.inr rfl,rfl⟩

private theorem omitted_triangles_inter {Q : Set Point} {a b : Point} :
    (Q \ {a}) ∩ (Q \ {b}) = Q \ {a,b} := by
  ext x
  simp only [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
  tauto

/-- A proper crossing makes the opposite diagonal exchange an admissible
    move whenever its two old triangles belong to the mesh. -/
theorem flip_crossing_diagonal {P : Set Point} {T : Set (Set Point)}
    (hP : P.Finite) (hgp : GeneralPosition P) (hT : FullMesh P T)
    (p : Fin 4 → Point) (hp : Function.Injective p) (hsub : range p ⊆ P)
    (hc : (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty)
    (hA : range p \ {p 0} ∈ T) (hB : range p \ {p 1} ∈ T) :
    ∃ U, FullMesh P U ∧ DiagonalFlip P T U ∧
      U = (T \ {range p \ {p 0},range p \ {p 1}}) ∪
        {range p \ {p 2},range p \ {p 3}} := by
  classical
  let Q := range p
  let A : Set Point := {p 0,p 1}
  let B : Set Point := {p 2,p 3}
  have hQAB : A ∪ B = Q := by
    ext x
    change x ∈ A ∪ B ↔ x ∈ range p
    constructor
    · rintro (hx | hx)
      · rcases (show x = p 0 ∨ x = p 1 from hx) with rfl | rfl
        · exact mem_range_self 0
        · exact mem_range_self 1
      · rcases (show x = p 2 ∨ x = p 3 from hx) with rfl | rfl
        · exact mem_range_self 2
        · exact mem_range_self 3
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have ha : A ⊆ Q := hQAB ▸ Set.subset_union_left
  have hb : B ⊆ Q := hQAB ▸ Set.subset_union_right
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases (show x = p 0 ∨ x = p 1 from hx) with hl | hl <;>
      rcases (show x = p 2 ∨ x = p 3 from hy) with hr | hr
    all_goals
      have he := hp (hl.symm.trans hr)
      exact (by decide : _ ≠ _) he
  have hca : A.ncard = 2 := Set.ncard_eq_two.mpr ⟨p 0,p 1,fun h => (by decide : (0 : Fin 4) ≠ 1) (hp h),rfl⟩
  have hcb : B.ncard = 2 := Set.ncard_eq_two.mpr ⟨p 2,p 3,fun h => (by decide : (2 : Fin 4) ≠ 3) (hp h),rfl⟩
  have hQc : Q.ncard = 4 := by rw [← hQAB,ncard_union_eq hd (finite_of_ncard_ne_zero (by omega)) (finite_of_ncard_ne_zero (by omega)),hca,hcb]
  have hi3 (v : Fin 3 → Fin 4) (hv : Function.Injective v) :
      AffineIndependent ℝ (p ∘ v) := by
    have hj := hp.comp hv
    have hcard : (range (p ∘ v)).ncard = 3 := by
      rw [← image_univ,ncard_image_of_injective _ hj,ncard_univ]
      simp
    have hsubset : range (p ∘ v) ⊆ P := by
      rintro _ ⟨i,hi⟩
      exact hsub (show (p ∘ v) i ∈ range p from mem_range_self (v i)) |> fun h => hi ▸ h
    let e : Fin 3 ↪ range (p ∘ v) :=
      ⟨fun i => ⟨(p ∘ v) i,mem_range_self i⟩,
        fun _ _ he => hj (congrArg (fun r : range (p ∘ v) => r.val) he)⟩
    exact (hgp _ hsubset hcard).comp_embedding e
  have hind : AffineIndependent ℝ (fun i : Fin 3 => p i.succ) := hi3 Fin.succ (Fin.succ_injective 3)
  let q := p ∘ flipIndex
  have hq : Function.Injective q := hp.comp flipIndex_involutive.injective
  have hqQ : range q = Q := by
    unfold q Q
    rw [range_comp,flipIndex_involutive.surjective.range_eq,image_univ]
  have hqc : (openSegment ℝ (q 0) (q 1) ∩ openSegment ℝ (q 2) (q 3)).Nonempty := by
    change (openSegment ℝ (p 2) (p 3) ∩ openSegment ℝ (p 0) (p 1)).Nonempty
    simpa only [Set.inter_comm] using hc
  have hqind : AffineIndependent ℝ (fun i : Fin 3 => q i.succ) :=
    hi3 (flipIndex ∘ Fin.succ) (flipIndex_involutive.injective.comp (Fin.succ_injective 3))
  let C := Q \ {p 2}
  let D := Q \ {p 3}
  have hpoints : Q ⊆ C ∪ D := by
    intro x hx
    by_cases he : x = p 2
    · exact Or.inr ⟨hx,fun hh => (by decide : (2 : Fin 4) ≠ 3) (hp (he.symm.trans hh))⟩
    · exact Or.inl ⟨hx,he⟩
  have hCD : C ∩ D = A := by
    unfold C D
    rw [omitted_triangles_inter]
    change Q \ B = A
    rw [← hQAB,Set.union_sdiff_right]
    exact Set.Subset.antisymm Set.sdiff_subset (fun _ hx => ⟨hx,Set.disjoint_left.mp hd hx⟩)
  have hCcover : convexHull ℝ Q = convexHull ℝ C ∪ convexHull ℝ D := by
    have ht := hull_covered_by_diagonal_triangles q hq hqc
    rw [hqQ] at ht
    exact ht
  have hCinter : convexHull ℝ C ∩ convexHull ℝ D = convexHull ℝ (C ∩ D) := by
    rw [hCD]
    have ht := two_triangles_share_diagonal q hq hqind hqc
    rw [hqQ] at ht
    exact ht
  have hCcard : C.ncard = 3 := by
    unfold C
    rw [ncard_sdiff_singleton_of_mem (mem_range_self 2),hQc]
  have hDcard : D.ncard = 3 := by
    unfold D
    rw [ncard_sdiff_singleton_of_mem (mem_range_self 3),hQc]
  let U := (T \ {Q \ {p 0},Q \ {p 1}}) ∪ {C,D}
  have hU : FullMesh P U := replace_quadrilateral_triangles hP hgp hT p hp hind hc
    hA hB Set.sdiff_subset Set.sdiff_subset Set.sdiff_subset Set.sdiff_subset hsub
    hCcard hDcard (hull_covered_by_diagonal_triangles p hp hc) hCcover hpoints hCinter
  have others_absent : Disjoint T {C,D} := by
    apply Set.disjoint_left.mpr
    intro S hs ht
    have hcOrig := hc
    obtain ⟨x,hx1,hx2⟩ := hc
    rcases (show S = C ∨ S = D from ht) with hSC | hSD
    all_goals
      have hz : x ∈ convexHull ℝ S := by
        rw [‹S = _›]
        apply convexHull_mono (s := A)
        · rintro y (hy | hy)
          · rw [hy]
            exact ⟨mem_range_self 0,fun h => (by decide : _ ≠ _) (hp h)⟩
          · rw [hy]
            exact ⟨mem_range_self 1,fun h => (by decide : _ ≠ _) (hp h)⟩
        · change x ∈ convexHull ℝ {p 0,p 1}
          rw [convexHull_pair]
          exact openSegment_subset_segment _ _ _ hx1
      have ha1 : p 0 ∈ S := by
        rw [‹S = _›]
        exact ⟨mem_range_self 0, fun h => (by decide : _ ≠ _) (hp h)⟩
      have hbx : p 0 ∉ Q \ {p 0} := fun h => h.2 rfl
      have he : S ≠ Q \ {p 0} := fun e => hbx (e ▸ ha1)
      have hboundary := triangle_avoids_other_patch_interior hP hgp hT hs
        ({Q \ {p 0},Q \ {p 1}} : Finset (Set Point)) (by
          intro X hX
          rcases (show X = Q \ {p 0} ∨ X = Q \ {p 1} by simpa using hX) with hX | hX
          · exact hX.symm ▸ ⟨hA,he⟩
          · have hp1 : p 1 ∈ S := by
              rw [‹S = _›]
              exact ⟨mem_range_self 1,fun e => (by decide : _ ≠ _) (hp e)⟩
            have hne : S ≠ Q \ {p 1} := fun e =>
              (show p 1 ∈ Q \ {p 1} from e ▸ hp1).2 rfl
            exact hX.symm ▸ ⟨hB,hne⟩)
      have hpatch : (⋃ E ∈ ({Q \ {p 0},Q \ {p 1}} : Finset (Set Point)),
          convexHull ℝ E) = convexHull ℝ Q := by
        rw [hull_covered_by_diagonal_triangles p hp hcOrig]
        ext z
        simp [Q]
      rw [hpatch] at hboundary
      obtain ⟨a,b,ha,hb,hab,he1⟩ := hx1
      obtain ⟨c,d,hc,hd,hcd,he2⟩ := hx2
      let w : Fin 4 → ℝ := ![a/2,b/2,c/2,d/2]
      have hpos (i : Fin 4) : 0 < w i := by
        fin_cases i
        · exact div_pos ha (by norm_num)
        · exact div_pos hb (by norm_num)
        · exact div_pos hc (by norm_num)
        · exact div_pos hd (by norm_num)
      have hw : represents p x w := by
        refine ⟨fun i => (hpos i).le, ?_, ?_⟩
        · rw [Fin.sum_univ_four]
          change a/2+b/2+c/2+d/2=1
          linarith
        · rw [Fin.sum_univ_four]
          change (a/2) • p 0 + (b/2) • p 1 + (c/2) • p 2 + (d/2) • p 3 = x
          let l := a • p 0 + b • p 1
          let r := c • p 2 + d • p 3
          have hl : l = x := he1
          have hr : r = x := he2
          calc
            _ = (1/2 : ℝ) • l + (1/2 : ℝ) • r := by dsimp [l,r]; module
            _ = x := by rw [hl,hr]; module
      exact Set.disjoint_left.mp hboundary hz (interior_of_positive_quad p hind hw hpos)
  refine ⟨U,hU,⟨A,B,ha.trans hsub,hb.trans hsub,hd,hca,hcb,?_,?_,?_,?_⟩,rfl⟩
  · change (convexHull ℝ {p 0,p 1} ∩ convexHull ℝ {p 2,p 3}).Nonempty
    rw [convexHull_pair,convexHull_pair]
    exact hc.mono (Set.inter_subset_inter (openSegment_subset_segment ..) (openSegment_subset_segment ..))
  · rw [hQAB,omissions_pair]
    rintro E (he | he)
    · exact he.symm ▸ hA
    · exact he.symm ▸ hB
  · rwa [hQAB,omissions_pair]
  · rw [hQAB,omissions_pair,omissions_pair]

end D5.S3.Geometry.PlanarTriangulation
