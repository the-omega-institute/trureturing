/- GID: D5/S3/Geometry/PlanarTriangulation/Lawson
   generality: G
   mirror-B: D5/B/S3/Geometry/PlanarTriangulation/Lawson
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full planar triangulations exist and any two are connected by finitely many diagonal flips. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.ImprovingFlip
import D5.S3.Geometry.PlanarTriangulation.Weights.GenericHeights

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

private theorem full_mesh_data {P : Set Point} (hP : P.Finite) (hc : 3 ≤ P.ncard)
    (hg : GeneralPosition P) :
    (∃ T, FullMesh P T) ∧ ∀ A B : Mesh P, Relation.ReflTransGen Flip A B := by
  classical
  let _ := hP.fintype
  let p : P → Point := Subtype.val
  have hp : Function.Injective p := Subtype.val_injective
  have hcard : 3 ≤ Fintype.card P := by simpa using hc
  have hr : Set.range p = P := Subtype.range_coe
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
      (⟨fun i : S => (⟨i.val,hST i.property⟩ : T),
        fun _ _ h => Subtype.ext (congrArg (fun i : T => i.val) h)⟩)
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
  constructor
  · obtain ⟨T, hT⟩ := mesh_of_exposed_heights p hp h hh all_indep hin hv
    exact ⟨T, hr ▸ hT⟩
  · intro A B
    have hgr : GeneralPosition (range p) := hr.symm ▸ hg
    let X : Mesh (range p) := ⟨A.val,hr.symm ▸ A.property⟩
    let Y : Mesh (range p) := ⟨B.val,hr.symm ▸ B.property⟩
    have hXY := meshes_connected p hp hgr h hh all_indep hv X Y
    let toP (M : Mesh (range p)) : Mesh P := ⟨M.val,
      Eq.mp (congrArg (fun Q => FullMesh Q M.val) hr) M.property⟩
    have liftRel {S T : Mesh (range p)} (hST : Flip S T) : Flip (toP S) (toP T) :=
      Eq.mp (congrArg (fun Q => DiagonalFlip Q S.val T.val ∨ DiagonalFlip Q T.val S.val) hr) hST
    have hmap {M : Mesh (range p)} (hXM : Relation.ReflTransGen Flip X M) :
        Relation.ReflTransGen Flip (toP X) (toP M) := by
      induction hXM with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (liftRel hstep)
    exact hmap hXY

/-- Lawson's planar triangulation theorem, with the full-mesh condition
    retained throughout the finite sequence. -/
theorem exists_and_connected (P : Set Point) (hP : P.Finite) (hcard : 3 ≤ P.ncard)
    (hgp : GeneralPosition P) :
    (∃ T, FullMesh P T) ∧
    ∀ T U, FullMesh P T → FullMesh P U →
      ∃ (m : ℕ) (F : ℕ → Set (Set Point)),
        F 0 = T ∧ F m = U ∧ (∀ i ≤ m, FullMesh P (F i)) ∧
        (∀ i < m, DiagonalFlip P (F i) (F (i + 1)) ∨ DiagonalFlip P (F (i + 1)) (F i)) := by
  obtain ⟨existsMesh, connected⟩ := full_mesh_data hP hcard hgp
  refine ⟨existsMesh, ?_⟩
  intro T U hT hU
  exact finite_flip_path (connected ⟨T, hT⟩ ⟨U, hU⟩)

end D5.S3.Geometry.PlanarTriangulation
