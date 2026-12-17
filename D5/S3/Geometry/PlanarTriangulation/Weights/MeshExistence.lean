/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/MeshExistence
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A generic lifting gives a full triangulation of a finite spanning planar set. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.GenericHeights

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

theorem full_mesh_exists {P : Set Point} (hP : P.Finite) (hc : 3 ≤ P.ncard)
    (hg : GeneralPosition P) : ∃ T, FullMesh P T := by
  classical
  let _ := hP.fintype
  let p : P → Point := Subtype.val
  have hp : Function.Injective p := Subtype.val_injective
  have hcard : 3 ≤ Fintype.card P := by simpa using hc
  have tri_indep (S : Finset P) (hs : S.card = 3) :
      AffineIndependent ℝ (fun i : S => p i) := by
    have hsub : p '' (S : Set P) ⊆ P := by
      rintro _ ⟨i,_,rfl⟩
      exact i.property
    have hsize : (p '' (S : Set P)).ncard = 3 := by simpa [ncard_image_of_injective _ hp]
    exact (affineIndepOn_iff_image (k := ℝ) hp.injOn).mpr (hg _ hsub hsize)
  have all_indep (S : Finset P) (hs : S.card ≤ 3) :
      AffineIndependent ℝ (fun i : S => p i) := by
    obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq (subset_univ S) hs (by simpa using hcard)
    exact (tri_indep T hT).comp_embedding
      (⟨fun i : S => (⟨i.val,hST i.property⟩ : T), fun _ _ h => Subtype.ext (congrArg (fun i : T => i.val) h)⟩)
  have htop : affineSpan ℝ (Set.range p) = ⊤ := by
    obtain ⟨S,_,hcS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (by simpa using hcard)
    let v : S → Point := fun i => p i
    have ht : affineSpan ℝ (Set.range v) = ⊤ :=
      (tri_indep S hcS).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simpa [Point, Module.finrank_fintype_fun_eq_card] using hcS)
    exact top_unique (ht ▸ affineSpan_mono ℝ (fun _ ⟨i,hi⟩ => ⟨i.val,hi⟩))
  have hin := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr htop
  obtain ⟨e,he,hmargin⟩ := exposed_near_square_height p hp
  let U : Set (P → ℝ) := ⋂ i : P, {h | |h i - squareHeight (p i)| < e}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const)
  have hUn : U.Nonempty := ⟨fun i => squareHeight (p i), mem_iInter.mpr (fun i => by simpa using he)⟩
  obtain ⟨h,hh,hnear⟩ := (generic_heights_dense p tri_indep).exists_mem_open hU hUn
  have hv := hmargin h (fun i => mem_iInter.mp hnear i)
  obtain ⟨T,hT⟩ := mesh_of_exposed_heights p hp h hh all_indep hin hv
  have hr : Set.range p = P := Subtype.range_coe
  exact ⟨T,hr ▸ hT⟩

end D5.S3.Geometry.PlanarTriangulation
