/- GID: D5/S3/Geometry/PlanarTriangulation/Flip/PatchIntersection
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal patch intersection lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Flip.QuadBoundary

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

theorem patch_boundary_intersection {P A : Set Point} {T : Set (Set Point)}
    (hT : FullMesh P T) (hA : A ∈ T) (p : Fin 4 → Point)
    (hp : Function.Injective p)
    (hind : AffineIndependent ℝ (fun i : Fin 3 => p i.succ))
    (hc : (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty)
    (hboundary : Disjoint (convexHull ℝ A) (interior (convexHull ℝ (Set.range p))))
    (cover : ∀ x ∈ convexHull ℝ (Set.range p), ∃ B ∈ T, B ⊆ Set.range p ∧ x ∈ convexHull ℝ B)
    {S : Set Point} (hS : S ⊆ Set.range p) :
    convexHull ℝ A ∩ convexHull ℝ S = convexHull ℝ (A ∩ S) := by
  classical
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  intro x hx
  obtain ⟨B,hB,hBQ,hxB⟩ := cover x (convexHull_mono hS hx.2)
  have hxAB : x ∈ convexHull ℝ (A ∩ B) := by
    rw [← hT.2.2.2 A hA B hB]
    exact ⟨hx.1,hxB⟩
  let vertices (U : Set Point) : Finset (Fin 4) :=
    Finset.univ.filter (fun i => p i ∈ U)
  have image_pullback (U : Set Point) (hU : U ⊆ Set.range p) :
      p '' (vertices U : Set (Fin 4)) = U := by
    ext y
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hy
      obtain ⟨i,rfl⟩ := hU hy
      exact ⟨i,mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
  let C := vertices (A ∩ B)
  let D := vertices S
  have eC : p '' (C : Set (Fin 4)) = A ∩ B :=
    image_pullback (A ∩ B) (inter_subset_right.trans hBQ)
  have eD : p '' (D : Set (Fin 4)) = S := image_pullback S hS
  obtain ⟨u,hu,huC⟩ := weights_from_supported_hull p hp C (eC.symm ▸ hxAB)
  obtain ⟨v,hv,hvD⟩ := weights_from_supported_hull p hp D (eD.symm ▸ hx.2)
  have he := unique_quad_boundary_weights p hind hc (Set.disjoint_left.mp hboundary hx.1) hu hv
  have hs : supportedOn (C ∩ D) u := by
    intro i hi
    by_cases hci : i ∈ C
    · rw [he]
      exact hvD i (fun hdi => hi (Finset.mem_inter.mpr ⟨hci,hdi⟩))
    · exact huC i hci
  have hh := supported_hull_from_weights p (C ∩ D) hu hs
  rw [Finset.coe_inter, Set.image_inter hp, eC, eD] at hh
  have hsub : (A ∩ B) ∩ S ⊆ A ∩ S := fun _ h => ⟨h.1.1,h.2⟩
  exact convexHull_mono hsub hh

end D5.S3.Geometry.PlanarTriangulation
