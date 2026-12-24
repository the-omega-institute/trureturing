/- GID: D5/S3/Geometry/PlanarTriangulation/Flip/ReplacePatch
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal replace patch lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Flip.PatchIntersection

namespace D5.S3.Geometry.PlanarTriangulation

open Set

private theorem hull_patch_two (A B : Set Point) :
    (⋃ D ∈ ({A, B} : Finset (Set Point)), convexHull ℝ D) =
      convexHull ℝ A ∪ convexHull ℝ B := by
  classical
  ext x
  simp

theorem replace_quadrilateral_triangles {P : Set Point} {T : Set (Set Point)}
    (hP : P.Finite) (hgp : GeneralPosition P) (hT : FullMesh P T)
    (p : Fin 4 → Point) (hp : Function.Injective p)
    (hind : AffineIndependent ℝ (fun i : Fin 3 => p i.succ))
    (hc : (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty)
    {A B C D : Set Point}
    (hA : A ∈ T) (hB : B ∈ T)
    (hAQ : A ⊆ Set.range p) (hBQ : B ⊆ Set.range p)
    (hCQ : C ⊆ Set.range p) (hDQ : D ⊆ Set.range p)
    (hQP : Set.range p ⊆ P)
    (hC : C.ncard = 3) (hD : D.ncard = 3)
    (hcover₁ : convexHull ℝ (Set.range p) = convexHull ℝ A ∪ convexHull ℝ B)
    (hcover₂ : convexHull ℝ (Set.range p) = convexHull ℝ C ∪ convexHull ℝ D)
    (hpoints : Set.range p ⊆ C ∪ D)
    (hinter : convexHull ℝ C ∩ convexHull ℝ D = convexHull ℝ (C ∩ D)) :
    FullMesh P ((T \ {A,B}) ∪ {C,D}) := by
  classical
  let U := T \ {A,B}
  have hstay (E : Set Point) (hE : E ∈ U) (S : Set Point) (hS : S ⊆ Set.range p) :
      convexHull ℝ E ∩ convexHull ℝ S = convexHull ℝ (E ∩ S) := by
    have hh := triangle_avoids_other_patch_interior hP hgp hT hE.1 ({A,B} : Finset _) (by
      intro V hV
      have he : V = A ∨ V = B := by simpa using hV
      rcases he with rfl | rfl
      · exact ⟨hA,fun e => hE.2 (Or.inl e)⟩
      · exact ⟨hB,fun e => hE.2 (Or.inr e)⟩)
    rw [hull_patch_two,← hcover₁] at hh
    exact patch_boundary_intersection hT hE.1 p hp hind hc hh (fun x hx => by
      rw [hcover₁] at hx
      exact hx.elim (fun h => ⟨A,hA,hAQ,h⟩) (fun h => ⟨B,hB,hBQ,h⟩)) hS
  refine ⟨?_,?_,?_,?_⟩
  · intro E hE
    rcases hE with he | he
    · exact hT.1 E he.1
    · rcases (show E = C ∨ E = D from he) with rfl | rfl
      · exact ⟨hCQ.trans hQP,hC⟩
      · exact ⟨hDQ.trans hQP,hD⟩
  · intro x hx
    obtain ⟨E,hE,hxE⟩ := hT.2.1 x hx
    by_cases h : E ∈ U
    · exact ⟨E,Or.inl h,hxE⟩
    · have he : E ∈ ({A,B} : Set (Set Point)) := by
        by_contra hn
        exact h ⟨hE,hn⟩
      have hxQ : x ∈ Set.range p := he.elim (fun e : E = A => hAQ (e ▸ hxE))
        (fun e : E = B => hBQ (e ▸ hxE))
      exact (hpoints hxQ).elim (fun h => ⟨C,Or.inr (Or.inl rfl),h⟩)
        (fun h => ⟨D,Or.inr (Or.inr rfl),h⟩)
  · intro x hx
    obtain ⟨E,hE,hxE⟩ := hT.2.2.1 x hx
    by_cases h : E ∈ U
    · exact ⟨E,Or.inl h,hxE⟩
    · have he : E ∈ ({A,B} : Set (Set Point)) := by
        by_contra hn
        exact h ⟨hE,hn⟩
      have hxQ : x ∈ convexHull ℝ (Set.range p) := he.elim
        (fun e : E = A => convexHull_mono hAQ (e ▸ hxE))
        (fun e : E = B => convexHull_mono hBQ (e ▸ hxE))
      rw [hcover₂] at hxQ
      exact hxQ.elim (fun h => ⟨C,Or.inr (Or.inl rfl),h⟩)
        (fun h => ⟨D,Or.inr (Or.inr rfl),h⟩)
  · intro E hE F hF
    rcases hE with he | he <;> rcases hF with hf | hf
    · exact hT.2.2.2 E he.1 F hf.1
    · rcases (show F = C ∨ F = D from hf) with hFC | hFD
      · rw [hFC]
        exact hstay E he C hCQ
      · rw [hFD]
        exact hstay E he D hDQ
    · rw [inter_comm (convexHull ℝ E), inter_comm E]
      rcases (show E = C ∨ E = D from he) with hEC | hED
      · rw [hEC]
        exact hstay F hf C hCQ
      · rw [hED]
        exact hstay F hf D hDQ
    · rcases (show E = C ∨ E = D from he) with hEC | hED <;>
        rcases (show F = C ∨ F = D from hf) with hFC | hFD
      · simp [hEC,hFC]
      · simpa only [hEC,hFD] using hinter
      · rw [hED,hFC,inter_comm D C,inter_comm (convexHull ℝ D)]
        exact hinter
      · simp [hED,hFD]

end D5.S3.Geometry.PlanarTriangulation
