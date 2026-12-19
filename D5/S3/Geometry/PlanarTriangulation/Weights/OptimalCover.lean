/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/OptimalCover
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal optimal cover lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.OptimalMesh

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

theorem hull_of_optimal_triangles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p) (h : ι → ℝ)
    (hg : GeneralHeights p h)
    (hinterior : (interior (convexHull ℝ (Set.range p))).Nonempty) :
    ∀ x ∈ convexHull ℝ (Set.range p),
      ∃ S : Finset ι, S.card = 3 ∧ OptimalFace p h S ∧
        x ∈ convexHull ℝ (p '' (S : Set ι)) := by
  classical
  let H := convexHull ℝ (Set.range p)
  let A (S : Finset ι) : Set Point := convexHull ℝ (p '' (S : Set ι))
  let small := ⋃ S : Finset ι, if S.card < 3 then A S else ∅
  let covered := ⋃ S : Finset ι, if S.card = 3 ∧ OptimalFace p h S then A S else ∅
  have hH : IsClosed H := (Set.finite_range p).isClosed_convexHull (𝕜 := ℝ)
  have hclosed (S : Finset ι) : IsClosed (A S) := (S.finite_toSet.image p).isClosed_convexHull (𝕜 := ℝ)
  have hcsmall (S : Finset ι) (hS : S.card < 3) : IsNowhereDense (A S) := by
    apply (hclosed S).isNowhereDense_iff.mpr
    by_contra! hn
    have hne := hn
    have htop := (interior_convexHull_nonempty_iff_affineSpan_eq_top).mp hne
    have hdim : (S : Set ι).encard ≤ Module.finrank ℝ Point := by
      simp only [Point, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, encard_coe_eq_coe_finsetCard]
      exact_mod_cast (by omega : S.card ≤ 2)
    exact affineSpan_image_ne_top_of_encard_le_finrank ℝ S.finite_toSet hdim p htop
  have hsm : IsNowhereDense small := IsNowhereDense.iUnion (fun S => by
    by_cases hS : S.card < 3
    · simpa only [ite_eq_left hS] using hcsmall S hS
    · simpa only [ite_eq_right hS] using (isNowhereDense_empty (X := Point)))
  have hsclosed : IsClosed small := isClosed_iUnion_of_finite (fun S => by
    by_cases hS : S.card < 3 <;> simp [hS, hclosed S])
  have hcclosed : IsClosed covered := isClosed_iUnion_of_finite (fun S => by
    by_cases hS : S.card = 3 ∧ OptimalFace p h S <;> simp [hS, hclosed S])
  have hD : Dense smallᶜ := (isClosed_isNowhereDense_iff_compl.mp ⟨hsclosed,hsm⟩).2
  have interior_points : interior H ∩ smallᶜ ⊆ covered := by
    intro x hx
    obtain ⟨w,hw,hm⟩ := exists_min_height p hp h (interior_subset hx.1)
    let S := (univ : Finset ι).filter (fun i => 0 < w i)
    have hS : S.card ≤ 3 := support_card_at_most_three p h hg hw hm
    have hSx : x ∈ A S := supported_hull_from_weights p S hw (fun i hi => by
      have hn : ¬ 0 < w i := fun hpos => hi (mem_filter.mpr ⟨mem_univ i,hpos⟩)
      exact le_antisymm (le_of_not_gt hn) (hw.1 i))
    have hsize : S.card = 3 := by
      by_contra! hne
      exact hx.2 (mem_iUnion.mpr ⟨S, by rwa [ite_eq_left (lt_of_le_of_ne hS hne)]⟩)
    have hface : OptimalFace p h S := ⟨x,w,hw,fun i hi => (mem_filter.mp hi).2,hm⟩
    exact mem_iUnion.mpr ⟨S, by rwa [ite_eq_left (And.intro hsize hface)]⟩
  have hsub := (hD.open_subset_closure_inter (t := interior H) isOpen_interior).trans
    (closure_minimal interior_points hcclosed)
  have hHC : H ⊆ covered := by
    have he := (convex_convexHull ℝ (Set.range p)).closure_interior_eq_closure_of_nonempty_interior hinterior
    rw [hH.closure_eq] at he
    rw [← he]
    exact closure_minimal hsub hcclosed
  intro x hx
  obtain ⟨S,hS⟩ := mem_iUnion.mp (hHC hx)
  by_cases hh : S.card = 3 ∧ OptimalFace p h S
  · exact ⟨S,hh.1,hh.2,by simpa only [ite_eq_left hh] using hS⟩
  · simp [hh] at hS

end D5.S3.Geometry.PlanarTriangulation
