/- GID: D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/OrientedTetrahedronBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Homotopy.HomotopyGroup]
   utility: none
   digest: The alternating signed face classes of the actual ordered tetrahedron attachment. -/
import D5.S3.Geometry.Gluing.OrientedTetrahedronBoundaryPinch

/-! The straightened attachment splits along constant vertical cuts. Its four bands
give the signed classes of the original ordered faces. -/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap unitInterval

namespace D5.S3.Geometry.OrientedTetrahedronBoundary

open FiniteSimplexBoundarySphere (Simplex minCoord minCoord_le minCoord_attained
  continuous_minCoord FaceIndex faceCoordinateHomeomorph)
open FiniteThreeSkeletonQuotient (Tetrahedron cell boundary mem_boundary)
open FiniteSubcomplexCylinder (Subspace)
open FiniteConeCollapse (realization_mem_iff)
open CubeSphereWedge (Sphere sphereBase sphereQuotient)
open OrientedTriangleChart (squareSimplex)
open TetrahedronFacePinch (facet facetChart orderedFaces facetOrder)

open CubeSphereWedge (loopClass postcomposeLoop quotientLoop descendLoop sphereHomotopyOfClass)
open CompactWedgeFiniteFactor (FamilyWedge point base)
open FiniteTwoSkeletonQuotient (core sphereBase EvaluatesOnCharts)
open FiniteConeUnionWedge (Collapse)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K B : PreAbstractSimplicialComplex V}

private def bandLeft : Fin 4 → ℝ := ![2 / 5, 3 / 4, 0, 3 / 16]
private def bandRight : Fin 4 → ℝ := ![3 / 4, 1, 3 / 16, 2 / 5]

private theorem halfFanPatch_mem_band (j : Fin 3) (u : I^(Fin 2))
    (hu : ∀ k, fanLower k < u k ∧ u k < fanUpper k) :
    (halfFanPatch j u 0 : ℝ) ∈ Ioo (bandLeft j.succ) (bandRight j.succ) := by
  have h₀l : (1 / 4 : ℝ) < u 0 := by
    simpa [fanLower, fraction] using (show (fanLower 0 : ℝ) < u 0 from (hu 0).1)
  have h₀r : (u 0 : ℝ) < 1 / 2 := by
    simpa [fanUpper, fraction] using (show (u 0 : ℝ) < fanUpper 0 from (hu 0).2)
  have h₁l : (1 / 4 : ℝ) < u 1 := by
    simpa [fanLower, fraction] using (show (fanLower 1 : ℝ) < u 1 from (hu 1).1)
  have h₁r : (u 1 : ℝ) < 1 / 2 := by
    simpa [fanUpper, fraction] using (show (u 1 : ℝ) < fanUpper 1 from (hu 1).2)
  have hpos : 0 ≤ 1 - (u 0 : ℝ) / 2 := by linarith
  have hl := mul_le_mul_of_nonneg_left h₁l.le hpos
  have hh := mul_le_mul_of_nonneg_left h₁r.le hpos
  rw [(halfFanPatch_coordinates j u).1]
  fin_cases j <;> norm_num [bandLeft, bandRight, Set.mem_Ioo] <;>
    constructor <;> first | linarith | exact (show (0 : ℝ) < u 0 by linarith)

private theorem oppositePatch_mem_band (u : I^(Fin 2))
    (hu : ∀ k, patchLower k < u k ∧ u k < patchUpper k) :
    (oppositePatch u 0 : ℝ) ∈ Ioo (bandLeft 0) (bandRight 0) := by
  have hl : (patchLower 0 : ℝ) < u 0 := (hu 0).1
  have hh : (u 0 : ℝ) < patchUpper 0 := (hu 0).2
  norm_num [patchLower, patchUpper, fraction] at hl hh
  change 2 / 5 < (1 / 3 : ℝ) + (u 0 : ℝ) / 2 ∧ (1 / 3 : ℝ) + (u 0 : ℝ) / 2 < 3 / 4
  constructor <;> linarith

private theorem band_distinct {r : ℝ} {j k : Fin 4}
    (hj : r ∈ Ioo (bandLeft j) (bandRight j))
    (hk : r ∈ Ioo (bandLeft k) (bandRight k)) : j = k := by
  fin_cases j <;> fin_cases k <;>
    first | rfl | (norm_num [bandLeft, bandRight, Set.mem_Ioo] at hj hk; linarith)

private theorem straightenedPinch_on_band (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (z : I^(Fin 2))
    (hz : straightenedPinch i order z ≠ faceBase i) :
    ∃! k, (z 0 : ℝ) ∈ Ioo (bandLeft k) (bandRight k) := by
  rcases mem_opposite_or_halfFan i order z hz with ⟨u, rfl, hu⟩ | ⟨j, u, rfl, hu⟩
  · exact ⟨0, oppositePatch_mem_band u hu, fun _ h => band_distinct h (oppositePatch_mem_band u hu)⟩
  · exact ⟨j.succ, halfFanPatch_mem_band j u hu,
      fun _ h => band_distinct h (halfFanPatch_mem_band j u hu)⟩

private def bandCut : Fin 5 → I :=
  ![0, fraction 3 16 (by decide), fraction 2 5 (by decide), fraction 3 4 (by decide), 1]

private theorem straightenedPinch_at_cut (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (k : Fin 5) :
    GenLoop.toLoop 0 (straightenedPinch i order) (bandCut k) = GenLoop.const := by
  ext z
  rw [GenLoop.toLoop_apply]
  change straightenedPinch i order (Cube.insertAt 0 (bandCut k, z)) = faceBase i
  by_contra hz
  obtain ⟨j, hj, _⟩ := straightenedPinch_on_band i order _ hz
  have hcut : Cube.insertAt 0 (bandCut k, z) 0 = bandCut k := rfl
  rw [hcut] at hj
  fin_cases k <;> fin_cases j <;>
    norm_num [bandCut, bandLeft, bandRight, Set.mem_Ioo, fraction] at hj

private def pinchStrip (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (j k : Fin 5) :
    GenLoop (Fin 2) (FaceWedge i) (faceBase i) :=
  CubeStripCompression.restrictStrip (straightenedPinch i order) (bandCut j) (bandCut k)
    (straightenedPinch_at_cut i order j) (straightenedPinch_at_cut i order k)

private theorem pinchStrip_concat (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j k l : Fin 5) (hjk : (bandCut j : ℝ) < bandCut k) (hkl : (bandCut k : ℝ) < bandCut l) :
    loopClass (pinchStrip i order j l) =
      loopClass (pinchStrip i order k l) * loopClass (pinchStrip i order j k) := by
  exact (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (faceBase i))
    (CubeStripCompression.restrictStrip_concat _ _ _ _ _ _ _ hjk hkl)).trans
      (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm

/-- The four restrictions of the actual straightened attachment, in
left-to-right order. Their supported faces have deletion indices 2, 3, 0, 1. -/
def attachmentBand (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (k : Fin 4) :
    GenLoop (Fin 2) (Target K B) (base sphereBase) :=
  postcomposeLoop (TetrahedronFacePinch.toTriangleWedge i (orderedFaces i order))
    (by simp [TetrahedronFacePinch.toTriangleWedge, faceBase])
    (pinchStrip i order k.castSucc k.succ)

/-- The actual attaching map decomposes along three constant vertical cuts.
The four restrictions occupy equal-width strips after boundary-relative
reparametrization. -/
def attachmentBandHomotopy
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    ContinuousMap.HomotopyRel (ContinuousMap.comp ⟨e, e.continuous⟩
      ((FiniteThreeSkeletonQuotient.attaching K B).comp
        ⟨fun u => ⟨i, chart i order (sphereQuotient u)⟩,
          continuous_sigmaMk.comp ((chart i order).continuous.comp sphereQuotient.continuous)⟩))
      (GenLoop.transAt 0
        (GenLoop.transAt 0 (attachmentBand i order 0) (attachmentBand i order 1))
        (GenLoop.transAt 0 (attachmentBand i order 2) (attachmentBand i order 3))).1
      (Cube.boundary (Fin 2)) := by
  let f := TetrahedronFacePinch.toTriangleWedge (B := B) i (orderedFaces i order)
  let p := pinchStrip i order
  have hp : p 0 4 = straightenedPinch i order :=
    CubeStripCompression.restrictStrip_full _ _ _
  have hmid := pinchStrip_concat i order 0 2 4
    (by norm_num [bandCut, fraction]) (by norm_num [bandCut, fraction])
  have hleft := pinchStrip_concat i order 0 1 2
    (by norm_num [bandCut, fraction]) (by norm_num [bandCut, fraction])
  have hright := pinchStrip_concat i order 2 3 4
    (by norm_num [bandCut, fraction]) (by norm_num [bandCut, fraction])
  have h : GenLoop.Homotopic (straightenedPinch i order)
      (GenLoop.transAt 0 (GenLoop.transAt 0 (p 0 1) (p 1 2))
        (GenLoop.transAt 0 (p 2 3) (p 3 4))) := by
    refine Quotient.exact (s := GenLoop.Homotopic.setoid (Fin 2) (faceBase i)) ?_
    change loopClass (straightenedPinch i order) = loopClass _
    have hm (g h : GenLoop (Fin 2) (FaceWedge i) (faceBase i)) :
        loopClass (GenLoop.transAt 0 g h) = loopClass h * loopClass g :=
      (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm
    simp only [← hp, hm]
    exact hmid.trans (congrArg₂ (· * ·) hright hleft)
  refine (attachmentStraightening he i order).trans
    ((Classical.choice h).compContinuousMap f |>.cast rfl ?_)
  have hf : f (faceBase i) = base sphereBase := by
    simp [f, TetrahedronFacePinch.toTriangleWedge, faceBase]
  have hpost (a b : GenLoop (Fin 2) (FaceWedge i) (faceBase i)) :
      postcomposeLoop f hf (GenLoop.transAt 0 a b) =
        GenLoop.transAt 0 (postcomposeLoop f hf a) (postcomposeLoop f hf b) := by
    apply GenLoop.ext
    intro z
    change f (GenLoop.transAt 0 a b z) = _
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl
  change (postcomposeLoop f hf (GenLoop.transAt 0 (GenLoop.transAt 0 (p 0 1) (p 1 2))
    (GenLoop.transAt 0 (p 2 3) (p 3 4)))).1 = _
  rw [hpost, hpost, hpost]
  rfl

private def bandPoint (k : Fin 4) (z : I^(Fin 2)) : I^(Fin 2) :=
  Function.update z 0 ⟨(1 - (z 0 : ℝ)) * bandCut k.castSucc + (z 0 : ℝ) * bandCut k.succ,
    convex_Icc 0 1 (bandCut k.castSucc).2 (bandCut k.succ).2
      (sub_nonneg.mpr (z 0).2.2) (z 0).2.1 (by ring)⟩

private theorem bandPoint_coordinates (k : Fin 4) (z : I^(Fin 2)) :
    (bandPoint k z 0 : ℝ) = (1 - (z 0 : ℝ)) * bandLeft (![2, 3, 0, 1] k) +
      (z 0 : ℝ) * bandRight (![2, 3, 0, 1] k) ∧ bandPoint k z 1 = z 1 := by
  have hx : (bandPoint k z 0 : ℝ) =
      (1 - (z 0 : ℝ)) * bandCut k.castSucc + (z 0 : ℝ) * bandCut k.succ := by
    simp [bandPoint]
  refine ⟨hx.trans ?_, by simp [bandPoint]⟩
  fin_cases k <;> norm_num [bandCut, bandLeft, bandRight, fraction]

private theorem pinchStrip_apply_bandPoint (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (k : Fin 4) (z : I^(Fin 2)) :
    pinchStrip i order k.castSucc k.succ z = straightenedPinch i order (bandPoint k z) := by
  unfold pinchStrip
  rw [CubeStripCompression.restrictStrip_apply]
  rfl

private theorem bandPoint_mem {i : Tetrahedron K} {order : Fin 4 ≃ FaceIndex V i.val}
    (k : Fin 4) (z : I^(Fin 2)) (hz : straightenedPinch i order (bandPoint k z) ≠ faceBase i) :
    (bandPoint k z 0 : ℝ) ∈ Ioo (bandLeft (![2, 3, 0, 1] k)) (bandRight (![2, 3, 0, 1] k)) := by
  have hn : z ∉ Cube.boundary (Fin 2) := fun h => hz
    ((pinchStrip_apply_bandPoint i order k z).symm.trans (GenLoop.boundary _ _ h))
  have h₀ : z 0 ≠ 0 := fun h => hn ⟨0, Or.inl h⟩
  have h₁ : z 0 ≠ 1 := fun h => hn ⟨0, Or.inr h⟩
  have hl : (0 : ℝ) < z 0 := lt_of_le_of_ne (z 0).2.1 (Ne.symm (fun h => h₀ (Subtype.ext h)))
  have hr : (z 0 : ℝ) < 1 := lt_of_le_of_ne (z 0).2.2 (fun h => h₁ (Subtype.ext h))
  rw [Set.mem_Ioo, (bandPoint_coordinates k z).1]
  fin_cases k <;> norm_num [bandLeft, bandRight, Set.mem_Ioo] <;>
    constructor <;> first
      | exact hl
      | exact hr
      | linarith only [hl, hr]

private theorem attachmentBand_apply (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (k : Fin 4) (z : I^(Fin 2)) :
    attachmentBand (B := B) i order k z =
      TetrahedronFacePinch.toTriangleWedge i (orderedFaces i order)
        (straightenedPinch i order (bandPoint k z)) :=
  congrArg (TetrahedronFacePinch.toTriangleWedge i (orderedFaces i order))
    (pinchStrip_apply_bandPoint i order k z)

private theorem band_point_face (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (v : FaceIndex V i.val) (w : I^(Fin 2)) :
    TetrahedronFacePinch.toTriangleWedge (B := B) i (orderedFaces i order)
        (point (fun _ => CubeSphereWedge.sphereBase) v (quotientLoop w)) =
      TetrahedronFacePinch.faceLoop i (orderedFaces i order) v w := by
  rw [TetrahedronFacePinch.toTriangleWedge, CubeSphereWedge.descendWedge_point]
  rfl

private def oppositeBandLower : I^(Fin 2) := ![fraction 1 6 (by decide), fraction 35 96 (by decide)]
private def oppositeBandUpper : I^(Fin 2) := ![fraction 11 21 (by decide), fraction 19 48 (by decide)]

private theorem oppositeBand_lt (k : Fin 2) : oppositeBandLower k < oppositeBandUpper k := by
  change (oppositeBandLower k : ℝ) < oppositeBandUpper k
  fin_cases k <;> norm_num [oppositeBandLower, oppositeBandUpper, fraction]

private theorem oppositeBand_coordinates (z u : I^(Fin 2)) :
    bandPoint 2 z = oppositePatch u ↔
      ∀ a, (z a : ℝ) = oppositeBandLower a + ((oppositeBandUpper a : ℝ) - oppositeBandLower a) *
        (((u a : ℝ) - patchLower a) / ((patchUpper a : ℝ) - patchLower a)) := by
  have hx := (bandPoint_coordinates 2 z).1
  norm_num [bandLeft, bandRight] at hx
  have hy := congrArg Subtype.val (bandPoint_coordinates 2 z).2
  constructor
  · intro h a
    have he := congrArg (fun w : I^(Fin 2) => (w a : ℝ)) h
    change (bandPoint 2 z a : ℝ) = 1 / 3 + (u a : ℝ) / 2 at he
    fin_cases a <;>
      norm_num [oppositeBandLower, oppositeBandUpper, patchLower, patchUpper, fraction] at he ⊢ <;>
      linarith
  · intro h
    funext a
    apply Subtype.ext
    change (bandPoint 2 z a : ℝ) = 1 / 3 + (u a : ℝ) / 2
    have he := h a
    fin_cases a <;>
      norm_num [oppositeBandLower, oppositeBandUpper, patchLower, patchUpper, fraction] at he ⊢ <;>
      linarith

private theorem oppositeBand_eq_rectangle (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    attachmentBand (B := B) i order 2 =
      CubeStripCompression.compressRectangle oppositeBandLower oppositeBandUpper oppositeBand_lt
        (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 0)) := by
  apply GenLoop.ext
  intro z
  let p := TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order 0)
  let q := CubeStripCompression.compressRectangle oppositeBandLower oppositeBandUpper oppositeBand_lt p
  have compare (u w : I^(Fin 2)) (hu : bandPoint 2 z = oppositePatch u)
      (hw : ∀ a, (u a : ℝ) = patchLower a + ((patchUpper a : ℝ) - patchLower a) * w a) :
      attachmentBand (B := B) i order 2 z = q z := by
    rw [attachmentBand_apply, hu, straightenedPinch_apply_opposite,
      CubeStripCompression.compressRectangle_apply_of_affine _ _ patch_lt _ _ w hw,
      band_point_face]
    symm
    apply CubeStripCompression.compressRectangle_apply_of_affine _ _ oppositeBand_lt _ _ w
    have hz := (oppositeBand_coordinates z u).mp hu
    intro a
    rw [hz a, hw a, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (show (patchLower a : ℝ) < patchUpper a from patch_lt a).ne')]
  by_cases hz : ∀ a, oppositeBandLower a < z a ∧ z a < oppositeBandUpper a
  · let w := CubeStripCompression.rectangleCoordinates oppositeBandLower oppositeBandUpper z
    have hw a : (w a : ℝ) = ((z a : ℝ) - oppositeBandLower a) /
        ((oppositeBandUpper a : ℝ) - oppositeBandLower a) := by
      have hd : 0 < (oppositeBandUpper a : ℝ) - oppositeBandLower a := sub_pos.mpr (oppositeBand_lt a)
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one
        ⟨div_nonneg (sub_nonneg.mpr (show (oppositeBandLower a : ℝ) ≤ z a from (hz a).1.le)) hd.le,
          (div_le_iff₀ hd).mpr (by linarith [show (z a : ℝ) < oppositeBandUpper a from (hz a).2])⟩)
    let u : I^(Fin 2) := fun a => ⟨patchLower a + ((patchUpper a : ℝ) - patchLower a) * w a,
      by
        have hd : 0 ≤ (patchUpper a : ℝ) - patchLower a := sub_nonneg.mpr (patch_lt a).le
        constructor
        · exact add_nonneg (patchLower a).2.1 (mul_nonneg hd (w a).2.1)
        · have h := mul_le_of_le_one_right hd (w a).2.2
          linarith [(patchUpper a).2.2]⟩
    apply compare u w _ (fun _ => rfl)
    apply (oppositeBand_coordinates z u).mpr
    intro a
    simp only [u, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (show (patchLower a : ℝ) < patchUpper a from patch_lt a).ne')]
    rw [hw, mul_div_cancel₀ _ (sub_ne_zero.mpr (show (oppositeBandLower a : ℝ) < oppositeBandUpper a from oppositeBand_lt a).ne')]
    ring
  · have hex : ∃ a, ¬ (oppositeBandLower a < z a ∧ z a < oppositeBandUpper a) := not_forall.mp hz
    obtain ⟨a, ha⟩ := hex
    have hbound : z a ≤ oppositeBandLower a ∨ oppositeBandUpper a ≤ z a := by
      by_cases h : oppositeBandLower a < z a
      · exact Or.inr (le_of_not_gt fun h' => ha ⟨h, h'⟩)
      · exact Or.inl (le_of_not_gt h)
    change attachmentBand (B := B) i order 2 z = q z
    rw [CubeStripCompression.compressRectangle_eq_base _ _ oppositeBand_lt p z a hbound,
      attachmentBand_apply]
    by_contra hn
    have hne : straightenedPinch i order (bandPoint 2 z) ≠ faceBase i := by
      intro he
      apply hn
      rw [he]
      simp [TetrahedronFacePinch.toTriangleWedge, faceBase]
    rcases mem_opposite_or_halfFan i order _ hne with ⟨u, hu, hint⟩ | ⟨j, u, hu, hint⟩
    · have he := (oppositeBand_coordinates z u).mp hu a
      have hd : 0 < (patchUpper a : ℝ) - patchLower a := sub_pos.mpr (patch_lt a)
      have hd' : 0 < (oppositeBandUpper a : ℝ) - oppositeBandLower a := sub_pos.mpr (oppositeBand_lt a)
      have h0 : 0 < ((u a : ℝ) - patchLower a) / ((patchUpper a : ℝ) - patchLower a) :=
        div_pos (sub_pos.mpr (hint a).1) hd
      have h1 : ((u a : ℝ) - patchLower a) / ((patchUpper a : ℝ) - patchLower a) < 1 :=
        (div_lt_iff₀ hd).mpr (by linarith [show (u a : ℝ) < patchUpper a from (hint a).2])
      rcases hbound with ha | ha
      · linarith [mul_pos hd' h0, show (z a : ℝ) ≤ oppositeBandLower a from ha]
      · have hh := mul_lt_mul_of_pos_left h1 hd'
        linarith [show (oppositeBandUpper a : ℝ) ≤ z a from ha]
    · have h := bandPoint_mem (i := i) (order := order) 2 z hne
      rw [hu] at h
      have he : j.succ = 0 := band_distinct (halfFanPatch_mem_band j u hint) h
      exact Fin.succ_ne_zero _ he

private theorem oppositeBand_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    loopClass (attachmentBand (B := B) i order 2) =
      loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 0)) := by
  rw [oppositeBand_eq_rectangle]
  exact (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (base (sphereBase (K := K) (B := B))))
    ⟨CubeStripCompression.rectangleHomotopy _ _ oppositeBand_lt _⟩).symm

private def mix (t a b : I) : I :=
  ⟨(1 - (t : ℝ)) * a + (t : ℝ) * b,
    convex_Icc 0 1 a.2 b.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩

private theorem continuous_mix : Continuous (fun w : I × I × I => mix w.1 w.2.1 w.2.2) :=
  Continuous.subtype_mk (by fun_prop) _

private theorem mix_zero (a b : I) : mix 0 a b = a := Subtype.ext (by simp [mix])
private theorem mix_one (a b : I) : mix 1 a b = b := Subtype.ext (by simp [mix])

private theorem mix_left (t a : I) : mix t 0 a ≤ a := by
  change (1 - (t : ℝ)) * 0 + (t : ℝ) * a ≤ a
  simpa using mul_le_of_le_one_left a.2.1 t.2.2

private theorem mix_right (t b : I) : b ≤ mix t 1 b := by
  change (b : ℝ) ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * b
  nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr b.2.2)]

private def rowSquare (e : Fin 2 ≃ Fin 2) (r s : I) : I^(Fin 2) :=
  fun k => ![r, s] (e.symm k)

private theorem rowSquare_first (e : Fin 2 ≃ Fin 2) (r s : I) :
    rowSquare e r s (e 0) = r := by simp [rowSquare]

private theorem rowSquare_second (e : Fin 2 ≃ Fin 2) (r s : I) :
    rowSquare e r s (e 1) = s := by simp [rowSquare]

private def supportedRowsHomotopy {X : Type*} [TopologicalSpace X] {x : X}
    (p q : GenLoop (Fin 2) X x) (e : Fin 2 ≃ Fin 2)
    (a b : I) (lo hi : C(I, I))
    (support : ∀ z, p z ≠ x → (a < z (e 0) ∧ z (e 0) < b) ∧
      lo (z (e 0)) < z (e 1) ∧ z (e 1) < hi (z (e 0)))
    (compare : ∀ z, let r := mix (z (e 0)) a b
      p (rowSquare e r (mix (z (e 1)) (lo r) (hi r))) = q z) :
    p.1.HomotopyRel q.1 (Cube.boundary (Fin 2)) := by
  let r (w : I × (I^(Fin 2))) := mix w.1 (w.2 (e 0)) (mix (w.2 (e 0)) a b)
  let s (w : I × (I^(Fin 2))) := mix w.1 (w.2 (e 1)) (mix (w.2 (e 1)) (lo (r w)) (hi (r w)))
  have hmix {A : Type} [TopologicalSpace A] {t u v : A → I}
      (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
      Continuous (fun w => mix (t w) (u w) (v w)) :=
    continuous_mix.comp (ht.prodMk (hu.prodMk hv))
  have hcoord (k : Fin 2) : Continuous (fun w : I × (I^(Fin 2)) => w.2 k) :=
    (continuous_apply k).comp continuous_snd
  have hr : Continuous r := hmix continuous_fst (hcoord (e 0))
    (hmix (hcoord (e 0)) continuous_const continuous_const)
  have hs : Continuous s := hmix continuous_fst (hcoord (e 1))
    (hmix (hcoord (e 1)) (lo.continuous.comp hr) (hi.continuous.comp hr))
  refine {
    toFun := fun w => p (rowSquare e (r w) (s w))
    continuous_toFun := p.1.continuous.comp (continuous_pi fun k => by
      obtain ⟨k, rfl⟩ := e.surjective k
      fin_cases k
      · change Continuous (fun w => rowSquare e (r w) (s w) (e 0))
        simpa only [rowSquare_first] using hr
      · change Continuous (fun w => rowSquare e (r w) (s w) (e 1))
        simpa only [rowSquare_second] using hs)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }
  · intro z
    change p (rowSquare e (r (0, z)) (s (0, z))) = p z
    congr 1
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    fin_cases k
    · change rowSquare e (r (0, z)) (s (0, z)) (e 0) = z (e 0)
      rw [rowSquare_first]
      exact mix_zero _ _
    · change rowSquare e (r (0, z)) (s (0, z)) (e 1) = z (e 1)
      rw [rowSquare_second]
      exact mix_zero _ _
  · intro z
    change p (rowSquare e (r (1, z)) (s (1, z))) = q z
    simpa only [r, s, mix_one] using compare z
  · rintro t z ⟨k, hk⟩
    change p (rowSquare e (r (t, z)) (s (t, z))) = p z
    rw [GenLoop.boundary p z ⟨k, hk⟩]
    by_contra h
    have hb := support _ h
    rw [rowSquare_first, rowSquare_second] at hb
    obtain ⟨k, rfl⟩ := e.surjective k
    fin_cases k
    · rcases hk with h₀ | h₁
      · exact (not_lt_of_ge (show r (t, z) ≤ a by
          change z (e 0) = 0 at h₀
          simp only [r, h₀, mix_zero]
          exact mix_left _ _)) hb.1.1
      · exact (not_lt_of_ge (show b ≤ r (t, z) by
          change z (e 0) = 1 at h₁
          simp only [r, h₁, mix_one]
          exact mix_right _ _)) hb.1.2
    · rcases hk with h₀ | h₁
      · exact (not_lt_of_ge (show s (t, z) ≤ lo (r (t, z)) by
          change z (e 1) = 0 at h₀
          simp only [s, h₀, mix_zero]
          exact mix_left _ _)) hb.2.1
      · exact (not_lt_of_ge (show hi (r (t, z)) ≤ s (t, z) by
          change z (e 1) = 1 at h₁
          simp only [s, h₁, mix_one]
          exact mix_right _ _)) hb.2.2

private def fanBandIndex : Fin 3 → Fin 4 := ![3, 0, 1]

private def fanAxes (j : Fin 3) : Fin 2 ≃ Fin 2 :=
  if j = 2 then Equiv.swap 0 1 else Equiv.refl _

private def fanBandLower : Fin 3 → I :=
  ![fraction 2 3 (by decide), fraction 4 9 (by decide), fraction 1 12 (by decide)]

private def fanBandUpper : Fin 3 → I :=
  ![fraction 5 6 (by decide), fraction 8 9 (by decide), fraction 1 6 (by decide)]

private def fanRadial (j : Fin 3) (r : ℝ) : ℝ := ![3 / 2 * (1 - r), 9 / 16 * r, 3 * r] j

private def fanTransverse (j : Fin 3) (r u : ℝ) : ℝ :=
  let v := fanRadial j r
  let d := (1 - v / 2) * u
  ![v / 3 + d, v / 3 + d / 2, (v / 3 + d / 2 - 3 / 16) * (80 / 17)] j

private def fanEdge (j : Fin 3) (u : ℝ) : C(I, I) :=
  ⟨fun r => projIcc 0 1 zero_le_one (fanTransverse j r u),
    continuous_projIcc.comp (by
      fin_cases j <;> simp [fanTransverse, fanRadial] <;> fun_prop)⟩

private theorem fanTransverse_mem (j : Fin 3) {v u : ℝ}
    (hv : v ∈ Icc (1 / 4 : ℝ) (1 / 2)) (hu : u ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    let d := (1 - v / 2) * u
    (![v / 3 + d, v / 3 + d / 2, (v / 3 + d / 2 - 3 / 16) * (80 / 17)] : Fin 3 → ℝ) j ∈
      Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ 1 - v / 2 := by linarith [hv.2]
  have hlo := mul_le_mul_of_nonneg_left hu.1 hp
  have hhi := mul_le_mul_of_nonneg_left hu.2 hp
  dsimp only
  fin_cases j <;> simp [Set.mem_Icc] <;>
    constructor <;> linarith [hv.1, hv.2]

private theorem fanBand_coordinates (j : Fin 3) (z u : I^(Fin 2)) :
    bandPoint (fanBandIndex j) z = halfFanPatch j u ↔
      (u 0 : ℝ) = fanRadial j (z (fanAxes j 0)) ∧
        (z (fanAxes j 1) : ℝ) = fanTransverse j (z (fanAxes j 0)) (u 1) := by
  obtain ⟨hx, hy⟩ := bandPoint_coordinates (fanBandIndex j) z
  obtain ⟨h₀, h₁⟩ := halfFanPatch_coordinates j u
  have hy' : (bandPoint (fanBandIndex j) z 1 : ℝ) = z 1 := congrArg Subtype.val hy
  have solve (h : (u 0 : ℝ) = fanRadial j (z (fanAxes j 0))) :
      (z (fanAxes j 1) : ℝ) = fanTransverse j (z (fanAxes j 0)) (u 1) ↔
        ((bandPoint (fanBandIndex j) z 0 : ℝ) = halfFanPatch j u 0 ∧
         (bandPoint (fanBandIndex j) z 1 : ℝ) = halfFanPatch j u 1) := by
    rw [hx, hy', h₀, h₁]
    unfold fanTransverse
    rw [← h]
    fin_cases j <;> simp [fanBandIndex, fanAxes, bandLeft, bandRight, fanRadial] at h ⊢
    · intro _
      linarith only [h]
    · intro _
      linarith only [h]
    · constructor
      · intro hh
        constructor <;> linarith only [h, hh]
      · rintro ⟨hh, _⟩
        linarith only [hh]
  constructor
  · intro h
    have he₀ : (bandPoint (fanBandIndex j) z 0 : ℝ) = halfFanPatch j u 0 :=
      congrArg (fun w : I^(Fin 2) => (w 0 : ℝ)) h
    have he₁ : (bandPoint (fanBandIndex j) z 1 : ℝ) = halfFanPatch j u 1 :=
      congrArg (fun w : I^(Fin 2) => (w 1 : ℝ)) h
    have he : (u 0 : ℝ) = fanRadial j (z (fanAxes j 0)) := by
      rw [hx, h₀] at he₀
      rw [hy', h₁] at he₁
      fin_cases j <;> simp [fanAxes, fanRadial, fanBandIndex, bandLeft, bandRight] at he₀ he₁ ⊢ <;>
        linarith only [he₀, he₁]
    exact ⟨he, (solve he).mpr ⟨he₀, he₁⟩⟩
  · rintro ⟨h, h'⟩
    obtain ⟨hx, hy⟩ := (solve h).mp h'
    funext k
    apply Subtype.ext
    fin_cases k
    · exact hx
    · exact hy

private theorem fanEdge_val (j : Fin 3) (r : I) {u : ℝ}
    (hv : fanRadial j r ∈ Icc (1 / 4 : ℝ) (1 / 2)) (hu : u ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    (fanEdge j u r : ℝ) = fanTransverse j r u :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (fanTransverse_mem j hv hu))

private theorem fanBand_support (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j : Fin 3) (z : I^(Fin 2))
    (hz : attachmentBand (B := B) i order (fanBandIndex j) z ≠ base sphereBase) :
    (fanBandLower j < z (fanAxes j 0) ∧ z (fanAxes j 0) < fanBandUpper j) ∧
      fanEdge j (1 / 4) (z (fanAxes j 0)) < z (fanAxes j 1) ∧
      z (fanAxes j 1) < fanEdge j (1 / 2) (z (fanAxes j 0)) := by
  have hne : straightenedPinch i order (bandPoint (fanBandIndex j) z) ≠ faceBase i := by
    intro h
    apply hz
    rw [attachmentBand_apply, h]
    simp [TetrahedronFacePinch.toTriangleWedge, faceBase]
  have hb := bandPoint_mem (fanBandIndex j) z hne
  have hidx : (![2, 3, 0, 1] : Fin 4 → Fin 4) (fanBandIndex j) = j.succ := by
    fin_cases j <;> decide
  rw [hidx] at hb
  rcases mem_opposite_or_halfFan i order _ hne with ⟨u, hu, hint⟩ | ⟨k, u, hu, hint⟩
  · rw [hu] at hb
    exact (Fin.succ_ne_zero j (band_distinct hb (oppositePatch_mem_band u hint))).elim
  · have hk : k = j := Fin.succ_injective _ (band_distinct
      (hu ▸ hb) (halfFanPatch_mem_band k u hint)).symm
    subst k
    obtain ⟨hr, hs⟩ := (fanBand_coordinates j z u).mp hu
    have hint' (a : Fin 2) : (1 / 4 : ℝ) < u a ∧ (u a : ℝ) < 1 / 2 := by
      simpa [fanLower, fanUpper, fraction] using
        (show (fanLower a : ℝ) < u a ∧ (u a : ℝ) < fanUpper a from hint a)
    let r := z (fanAxes j 0)
    have hv : fanRadial j r ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
      rw [← hr]
      exact ⟨(hint' 0).1.le, (hint' 0).2.le⟩
    constructor
    · have hh := hint' 0
      rw [hr] at hh
      change ((fanBandLower j : ℝ) < r ∧ (r : ℝ) < fanBandUpper j)
      change (1 / 4 : ℝ) < fanRadial j r ∧ fanRadial j r < 1 / 2 at hh
      fin_cases j <;> norm_num [fanBandLower, fanBandUpper, fanRadial, fraction] at hh ⊢ <;>
        constructor <;> linarith only [hh.1, hh.2]
    · change (fanEdge j (1 / 4) r : ℝ) < z (fanAxes j 1) ∧
        (z (fanAxes j 1) : ℝ) < fanEdge j (1 / 2) r
      rw [fanEdge_val j r hv (by norm_num), fanEdge_val j r hv (by norm_num), hs]
      change fanTransverse j r (1 / 4) < fanTransverse j r (u 1) ∧
        fanTransverse j r (u 1) < fanTransverse j r (1 / 2)
      have hp : 0 < 1 - fanRadial j r / 2 := by linarith [hv.2]
      have hl := mul_lt_mul_of_pos_left (hint' 1).1 hp
      have hh := mul_lt_mul_of_pos_left (hint' 1).2 hp
      unfold fanTransverse
      generalize fanRadial j r = v at hl hh ⊢
      fin_cases j <;> simp <;> constructor <;> linarith only [hl, hh]

private def fanSignedParameter (j : Fin 3) (r : I) : I :=
  if j = 0 then unitInterval.symm r else r

private def fanFaceLoop (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (j : Fin 3) :
    GenLoop (Fin 2) (Target K B) (base sphereBase) :=
  let f := TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order j.succ)
  GenLoop.congr _ (fanAxes j) (if j = 0 then GenLoop.symmAt 0 f else f)

private theorem fanFaceLoop_apply (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j : Fin 3) (z : I^(Fin 2)) :
    fanFaceLoop (B := B) i order j z =
      TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order j.succ)
        ![fanSignedParameter j (z (fanAxes j 0)), z (fanAxes j 1)] := by
  unfold fanFaceLoop fanSignedParameter
  split_ifs with h
  · change (GenLoop.symmAt 0 (TetrahedronFacePinch.faceLoop (B := B) i
      (orderedFaces i order) (order j.succ))) (fun k => z (fanAxes j k)) = _
    simp only [GenLoop.symmAt, GenLoop.coe_copy]
    congr 1
    funext a
    fin_cases a <;> simp
  · change TetrahedronFacePinch.faceLoop i _ _ (fun k => z (fanAxes j k)) = _
    congr 1
    funext a
    fin_cases a <;> rfl

private theorem fanBand_radial_mix (j : Fin 3) (w : I) :
    fanRadial j (mix w (fanBandLower j) (fanBandUpper j)) =
      (mix (fanSignedParameter j w) (fanLower 0) (fanUpper 0) : ℝ) := by
  fin_cases j <;> simp [fanRadial, mix, fanBandLower, fanBandUpper, fraction, fanLower, fanUpper,
    fanSignedParameter, unitInterval.symm] <;> ring

private theorem fanBand_transverse_mix (j : Fin 3) (r w : I)
    (hv : fanRadial j r ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    (mix w (fanEdge j (1 / 4) r) (fanEdge j (1 / 2) r) : ℝ) =
      fanTransverse j r (mix w (fanLower 1) (fanUpper 1)) := by
  change (1 - (w : ℝ)) * (fanEdge j (1 / 4) r) + (w : ℝ) * (fanEdge j (1 / 2) r) = _
  rw [fanEdge_val j r hv (by norm_num), fanEdge_val j r hv (by norm_num)]
  unfold fanTransverse
  generalize fanRadial j r = v
  fin_cases j <;> simp [mix, fanLower, fanUpper, fraction] <;> ring

private def fanBandHomotopy (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (j : Fin 3) :
    (attachmentBand (B := B) i order (fanBandIndex j)).1.HomotopyRel
      (fanFaceLoop (B := B) i order j).1 (Cube.boundary (Fin 2)) := by
  apply supportedRowsHomotopy _ _ (fanAxes j) (fanBandLower j) (fanBandUpper j)
    (fanEdge j (1 / 4)) (fanEdge j (1 / 2)) (fanBand_support i order j)
  intro z
  let w : I^(Fin 2) := ![fanSignedParameter j (z (fanAxes j 0)), z (fanAxes j 1)]
  let r := mix (z (fanAxes j 0)) (fanBandLower j) (fanBandUpper j)
  let s := mix (z (fanAxes j 1)) (fanEdge j (1 / 4) r) (fanEdge j (1 / 2) r)
  let u : I^(Fin 2) := fun a => mix (w a) (fanLower a) (fanUpper a)
  have hr : fanRadial j r = (u 0 : ℝ) := fanBand_radial_mix j _
  have hi (a : Fin 2) : (u a : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
    norm_num [u, mix, fanLower, fanUpper, fraction, Set.mem_Icc]
    constructor <;> linarith [(w a).2.1, (w a).2.2]
  have hs : (s : ℝ) = fanTransverse j r (u 1) :=
    fanBand_transverse_mix j r _ (hr ▸ hi 0)
  change attachmentBand (B := B) i order (fanBandIndex j) (rowSquare (fanAxes j) r s) =
    fanFaceLoop i order j z
  have hp : bandPoint (fanBandIndex j) (rowSquare (fanAxes j) r s) = halfFanPatch j u := by
    apply (fanBand_coordinates j _ u).mpr
    rw [rowSquare_first, rowSquare_second]
    exact ⟨hr.symm, hs⟩
  have hw (a : Fin 2) : (u a : ℝ) = fanLower a + ((fanUpper a : ℝ) - fanLower a) * w a := by
    change (1 - (w a : ℝ)) * (fanLower a : ℝ) + (w a : ℝ) * fanUpper a = _
    ring
  rw [attachmentBand_apply, hp, straightenedPinch_apply_halfFan,
    CubeStripCompression.compressRectangle_apply_of_affine _ _ fan_lt _ _ w hw,
    band_point_face, fanFaceLoop_apply]

/-- At the two endpoints the clamped linear map is a transpose and a
reflection, respectively. The determinant in the denominator keeps the
boundary outside the open square throughout the turn. -/
private def turnedSquare (t : I) (z : I^(Fin 2)) : I^(Fin 2) :=
  let a : ℝ := 1 - t
  let b : ℝ := t
  let d := a ^ 2 + b ^ 2
  let x : ℝ := 2 * (z 0 : ℝ) - 1
  let y : ℝ := 2 * (z 1 : ℝ) - 1
  fun k => projIcc 0 1 zero_le_one ((1 + ![a * y - b * x, a * x + b * y] k / d) / 2)

private theorem turn_den_pos (t : I) : 0 < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by
  nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]

private theorem continuous_turnedSquare :
    Continuous (fun w : I × (I^(Fin 2)) => turnedSquare w.1 w.2) := by
  apply continuous_pi
  intro k
  unfold turnedSquare
  apply continuous_projIcc.comp
  have h {f : I × (I^(Fin 2)) → ℝ} (hf : Continuous f) :
      Continuous (fun w => (1 + f w / ((1 - (w.1 : ℝ)) ^ 2 + (w.1 : ℝ) ^ 2)) / 2) :=
    (continuous_const.add (hf.div (by fun_prop) (fun w => (turn_den_pos w.1).ne'))).div_const 2
  apply h
  fin_cases k <;> simp <;> fun_prop

private theorem turnedSquare_boundary (t : I) (z : I^(Fin 2))
    (hz : z ∈ Cube.boundary (Fin 2)) : turnedSquare t z ∈ Cube.boundary (Fin 2) := by
  by_contra hn
  let a : ℝ := 1 - t
  let b : ℝ := t
  let d := a ^ 2 + b ^ 2
  let x : ℝ := 2 * (z 0 : ℝ) - 1
  let y : ℝ := 2 * (z 1 : ℝ) - 1
  let u := a * y - b * x
  let v := a * x + b * y
  have hd : 0 < d := turn_den_pos t
  have raw (k : Fin 2) : -d < ![u, v] k ∧ ![u, v] k < d := by
    let w := ![u, v] k
    have h₀ : 0 < (1 + w / d) / 2 := by
      by_contra h
      exact hn ⟨k, Or.inl (projIcc_of_le_left zero_le_one (le_of_not_gt h))⟩
    have h₁ : (1 + w / d) / 2 < 1 := by
      by_contra h
      exact hn ⟨k, Or.inr (projIcc_of_right_le zero_le_one (le_of_not_gt h))⟩
    have hl : (-1 : ℝ) < w / d := by linarith
    have hh : w / d < 1 := by linarith
    refine ⟨?_, ?_⟩
    · simpa using (lt_div_iff₀ hd).mp hl
    · simpa using (div_lt_iff₀ hd).mp hh
  have hu : |u| < d := abs_lt.mpr (raw 0)
  have hv : |v| < d := abs_lt.mpr (raw 1)
  let m := max |u| |v|
  have hm : m < d := max_lt hu hv
  have ha : 0 ≤ a := sub_nonneg.mpr t.2.2
  have hb : 0 ≤ b := t.2.1
  have bound (f g : ℝ) (hf : |f| ≤ m) (hg : |g| ≤ m) (s : ℝ) (hs : |s| ≤ 1) :
      |a * f + s * (b * g)| ≤ m := calc
    _ ≤ |a * f| + |s * (b * g)| := abs_add_le _ _
    _ ≤ a * m + b * m := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hf ha)
        ((mul_le_of_le_one_left (mul_nonneg hb (abs_nonneg g)) hs).trans
          (mul_le_mul_of_nonneg_left hg hb))
    _ = m := by dsimp [a, b]; ring
  have hx : |x| < 1 := by
    have he : d * x = a * v + (-1) * (b * u) := by dsimp [d, u, v]; ring
    have hh := bound v u (le_max_right _ _) (le_max_left _ _) (-1) (by norm_num)
    have hh' : |d * x| < d := (he ▸ hh).trans_lt hm
    rwa [abs_mul, abs_of_pos hd, mul_lt_iff_lt_one_right hd] at hh'
  have hy : |y| < 1 := by
    have he : d * y = a * u + 1 * (b * v) := by dsimp [d, u, v]; ring
    have hh := bound u v (le_max_left _ _) (le_max_right _ _) 1 (by norm_num)
    have hh' : |d * y| < d := (he ▸ hh).trans_lt hm
    rwa [abs_mul, abs_of_pos hd, mul_lt_iff_lt_one_right hd] at hh'
  obtain ⟨k, hk | hk⟩ := hz
  · fin_cases k
    · change z 0 = 0 at hk
      have he : x = -1 := by norm_num [x, hk]
      simp [he] at hx
    · change z 1 = 0 at hk
      have he : y = -1 := by norm_num [y, hk]
      simp [he] at hy
  · fin_cases k
    · change z 0 = 1 at hk
      have he : x = 1 := by norm_num [x, hk]
      simp [he] at hx
    · change z 1 = 1 at hk
      have he : y = 1 := by norm_num [y, hk]
      simp [he] at hy

private def swapReflectionHomotopy {X : Type*} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 2) X x) :
    (GenLoop.congr x (Equiv.swap 0 1) p).1.HomotopyRel
      (GenLoop.symmAt 0 p).1 (Cube.boundary (Fin 2)) := by
  refine {
    toFun := fun w => p (turnedSquare w.1 w.2)
    continuous_toFun := p.1.continuous.comp continuous_turnedSquare
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }
  · intro z
    change p (turnedSquare 0 z) = p (fun k => z (Equiv.swap 0 1 k))
    congr 1
    funext k
    fin_cases k
    · simp [turnedSquare]
    · simp [turnedSquare]
  · intro z
    change p (turnedSquare 1 z) = (GenLoop.symmAt 0 p) z
    simp only [GenLoop.symmAt, GenLoop.coe_copy]
    congr 1
    funext k
    fin_cases k
    · have h : (1 + (1 - 2 * (z 0 : ℝ))) / 2 = (unitInterval.symm (z 0) : ℝ) := by
        change _ = 1 - (z 0 : ℝ)
        ring
      change projIcc 0 1 zero_le_one
        ((1 + ((1 - (1 : ℝ)) * (2 * (z 1 : ℝ) - 1) - 1 * (2 * (z 0 : ℝ) - 1)) /
          ((1 - (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2)) / 2) = unitInterval.symm (z 0)
      ring_nf at h ⊢
      rw [h]
      exact projIcc_of_mem zero_le_one (unitInterval.symm (z 0)).2
    · simp [turnedSquare]
  · intro t z hz
    change p (turnedSquare t z) = (GenLoop.congr x (Equiv.swap 0 1) p) z
    rw [GenLoop.boundary _ _ hz]
    exact GenLoop.boundary p _ (turnedSquare_boundary t z hz)

private theorem fanBand_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j : Fin 3) :
    loopClass (attachmentBand (B := B) i order (fanBandIndex j)) =
      loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order j.succ)) ^
        (if j = 1 then (1 : ℤ) else -1) := by
  let f := fun k : Fin 3 =>
    TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order k.succ)
  have hc : loopClass (attachmentBand (B := B) i order (fanBandIndex j)) =
      loopClass (fanFaceLoop (B := B) i order j) :=
    Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (base (sphereBase (K := K) (B := B))))
      ⟨fanBandHomotopy i order j⟩
  rw [hc]
  fin_cases j
  · change loopClass (GenLoop.symmAt 0 (f 0)) = _
    norm_num
    exact (HomotopyGroup.inv_spec (i := (0 : Fin 2))).symm
  · change loopClass (f 1) = _
    norm_num [f]
  · change loopClass (GenLoop.congr _ (Equiv.swap 0 1) (f 2)) = _
    norm_num
    have hs : loopClass (GenLoop.congr _ (Equiv.swap 0 1) (f 2)) =
        loopClass (GenLoop.symmAt 0 (f 2)) :=
      Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (base (sphereBase (K := K) (B := B))))
        ⟨swapReflectionHomotopy (f 2)⟩
    exact hs.trans (HomotopyGroup.inv_spec (i := (0 : Fin 2))).symm

private theorem attachmentBands_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    loopClass (GenLoop.transAt 0
      (GenLoop.transAt 0 (attachmentBand (B := B) i order 0) (attachmentBand i order 1))
      (GenLoop.transAt 0 (attachmentBand i order 2) (attachmentBand i order 3))) =
      loopClass (TetrahedronFacePinch.fourFaceStrips (B := B) i order fanLower fanUpper fan_lt).loop := by
  let f := fun k : Fin 4 =>
    TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order k)
  let leaf (k : Fin 4) : CubeStripCompression.StripSubdivision (Target K B) (base sphereBase) :=
    .patch fanLower fanUpper fan_lt (decide (k = 1 ∨ k = 3)) (f (![2, 3, 0, 1] k))
  have hleaf (k : Fin 4) :
      loopClass (attachmentBand (B := B) i order k) = loopClass (leaf k).loop := by
    rw [CubeStripCompression.stripSubdivision_class]
    fin_cases k
    · simpa [fanBandIndex, leaf, CubeStripCompression.StripSubdivision.factors, f] using
        fanBand_class (B := B) i order 1
    · simpa [fanBandIndex, leaf, CubeStripCompression.StripSubdivision.factors, f] using
        fanBand_class (B := B) i order 2
    · simpa [leaf, CubeStripCompression.StripSubdivision.factors, f] using
        oppositeBand_class (B := B) i order
    · simpa [fanBandIndex, leaf, CubeStripCompression.StripSubdivision.factors, f] using
        fanBand_class (B := B) i order 0
  let strips := CubeStripCompression.StripSubdivision.split
    (.split (leaf 0) (leaf 1)) (.split (leaf 2) (leaf 3))
  have hm (p q : GenLoop (Fin 2) (Target K B) (base sphereBase)) :
      loopClass (GenLoop.transAt 0 p q) = loopClass q * loopClass p :=
    (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm
  calc
    _ = loopClass strips.loop := by
      simp only [strips, CubeStripCompression.StripSubdivision.loop, hm, hleaf]
    _ = _ := by
      rw [CubeStripCompression.stripSubdivision_class, CubeStripCompression.stripSubdivision_class]
      simp [strips, leaf, TetrahedronFacePinch.fourFaceStrips,
        CubeStripCompression.StripSubdivision.factors, f]
      ac_rfl

/-- The actual charted tetrahedron attachment has the alternating product of the
four ordered face classes. Each face is evaluated in the target wedge, so a
collapsed face contributes the constant class. -/
theorem attachment_class
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (p : GenLoop (Fin 2) (Target K B) (base sphereBase))
    (hp : ∀ u, p u =
      e (FiniteThreeSkeletonQuotient.attaching K B ⟨i, chart i order (sphereQuotient u)⟩)) :
    loopClass p =
      loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 0)) *
      (loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 1)))⁻¹ *
      loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 2)) *
      (loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 3)))⁻¹ := by
  have h := (attachmentBandHomotopy he i order).cast (ContinuousMap.ext hp).symm rfl
  refine (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (base (sphereBase (K := K) (B := B))))
    ⟨h⟩).trans ?_
  exact (attachmentBands_class i order).trans
    (TetrahedronFacePinch.fourFaceStrips_class i order fanLower fanUpper fan_lt)

#print axioms attachmentBandHomotopy
#print axioms attachment_class

end D5.S3.Geometry.OrientedTetrahedronBoundary
