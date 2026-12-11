/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalDevelopingCover
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalDevelopingCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spherical development has twenty-four regular sheets and six branch values. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBranchDisk
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletedSurface
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalSurfaceSeam
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalSurfaceTopology
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalTargetCap
import Mathlib.Topology.Covering.Basic

/-! Spherical development has twenty-four regular sheets and six branch values. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open Set Topology
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing

def regularSphere : Set UnitSphere := {p | ∀ axis sign, p ≠ signedUnit axis sign}

private theorem chart_edge_neighborhood (a b : ChartPoint) (j : Corner)
    (side : OpenSide a.2 j) (glue : GluePoints a b) :
    ∃ (e : Edge) (w : FrameAt (chartParity (lowerFace e))),
      Quot.mk GluePoints a ∈ seamRegion e w := by
  obtain ⟨e,w,q,same⟩ := glued_pair_on_edge_graph glue
  have lower : (closedEdgeGraph e w q).1 = a := congrArg Prod.fst same
  have qInside : OpenSide q.val j := by
    rw [← lower] at side
    exact side
  have jAt : transverse (lowerCorners e) = j := by
    by_contra different
    exact qInside.2 _ different q.property
  have near : NearSide (lowerCorners e) q.val := by
    intro t
    have endpoint : lowerCorners e t ≠ j := by
      rw [← jAt]
      intro contradict
      cases t
      · exact (lower_transverse_off_ends e).1 contradict.symm
      · exact (lower_transverse_off_ends e).2 contradict.symm
    exact lt_of_le_of_ne (q.val.property.2 _) (qInside.2 _ endpoint).symm
  exact ⟨e,w,⟨(closedEdgeGraph e w q).1,Or.inl ⟨rfl,near⟩,congrArg (Quot.mk GluePoints) lower⟩⟩

theorem regular_chart_has_seam (a : ChartPoint) (j : Corner) (side : OpenSide a.2 j) :
    ∃ (e : Edge) (w : FrameAt (chartParity (lowerFace e))),
      Quot.mk GluePoints a ∈ seamRegion e w := by
  cases grade : chartParity a.1.val.1
  · obtain ⟨b,_,glued⟩ := lower_open_side_has_neighbor a j grade side
    exact chart_edge_neighborhood a b j side glued
  · obtain ⟨b,_,glued⟩ := upper_open_side_has_neighbor a j grade side
    obtain ⟨k,lowerSide⟩ := lower_neighbor_is_open side glued
    obtain ⟨e,w,near⟩ := chart_edge_neighborhood b a k lowerSide glued
    exact ⟨e,w,Quot.sound glued ▸ near⟩

private theorem development_embedding_on_chart {U : Set CompletedFrameSpace} {V : Set UnitSphere}
    (openV : IsOpen V) (f : U ≃ₜ V) (agrees : ∀ x, (f x).val = completedDevelopment x.val) :
    IsOpenEmbedding (U.domRestrict completedDevelopment) := by
  have equality : U.domRestrict completedDevelopment = Subtype.val ∘ f := by
    funext x
    exact (agrees x).symm
  rw [equality]
  exact openV.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding

theorem completed_development_regular_local :
    IsLocalHomeomorphOn completedDevelopment (completedDevelopment ⁻¹' regularSphere) := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict (f := completedDevelopment) _).mpr
  intro x regular
  obtain ⟨a,rfl⟩ := Quot.exists_rep x
  let target := inSphere a.1 a.2
  by_cases someZero : ∃ i, target.val i = 0
  · obtain ⟨i,zero⟩ := someZero
    have others (j : Corner) (different : j ≠ i) : target.val j ≠ 0 := by
      intro alsoZero
      obtain ⟨ax,s,eq⟩ := two_zero_coordinates_force_axis target j i different alsoZero zero
      exact regular ax s eq
    have side := target_open_side_in_chart a target rfl i zero others
    obtain ⟨e,w,near⟩ := regular_chart_has_seam a _ side
    obtain ⟨openU,openV,h,agrees⟩ := regular_seam_development_is_local_homeomorphism e w
    exact ⟨seamRegion e w,openU.mem_nhds near,development_embedding_on_chart openV h agrees⟩
  · have inside := target_interior_chart_interior a (fun j h => someZero ⟨j,h⟩)
    have strict : a.2 ∈ openOctantPoints := fun j => lt_of_le_of_ne (a.2.property.2 j) (inside j).symm
    have near : Quot.mk GluePoints a ∈ interiorOfChart a.1 := ⟨a.2,strict,rfl⟩
    exact ⟨interiorOfChart a.1,(open_interior_of_chart a.1).mem_nhds near,
      development_embedding_on_chart (isOpen_signedChartOctant a.1)
        (interior_chart_development a.1) (fun _ => rfl)⟩

/-- The completed spherical development restricts to a covering map off the
six signed coordinate axes. Its regular fibers, including seams, have size 24. -/
theorem spherical_development_cover_on_regular_values :
    IsCoveringMapOn completedDevelopment regularSphere ∧
      ∀ p ∈ regularSphere, Nonempty ({x : CompletedFrameSpace // completedDevelopment x = p} ≃ Fin 24) := by
  let _ : T2Space CompletedFrameSpace := completed_development_hausdorff positive_octant_compact
  have sheetCount (p : UnitSphere) (regular : p ∈ regularSphere) :=
    spherical_off_axis_degree p regular
  refine ⟨completed_development_closed.isCoveringMapOn_of_isLocalHomeomorphOn ?_
    completed_development_regular_local,sheetCount⟩
  intro p regular
  obtain ⟨e⟩ := sheetCount p regular
  exact Set.finite_coe_iff.mp (Finite.of_injective e e.injective)

theorem signed_axis_points_injective :
    Function.Injective (fun a : Corner × Bool => signedUnit a.1 a.2) := by
  rintro ⟨i,si⟩ ⟨j,sj⟩ eq
  have atI := congrArg (fun y : UnitSphere => y.val i) eq
  change (if i = i then signValue si else 0) = (if i = j then signValue sj else 0) at atI
  rw [ite_eq_left rfl] at atI
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl] at atI
    have signs : si = sj := by
      cases si <;> cases sj <;> norm_num [signValue] at atI <;> rfl
    exact Prod.ext rfl signs
  · rw [ite_eq_right h] at atI
    cases si <;> norm_num [signValue] at atI

abbrev AxisValues :=
  {p : UnitSphere // ∃ (axis : Corner) (sign : Bool), p = signedUnit axis sign}

private noncomputable def axisValuesEquiv : AxisValues ≃ (Corner × Bool) := by
  let fromLabels (a : Corner × Bool) : AxisValues := ⟨signedUnit a.1 a.2,a.1,a.2,rfl⟩
  have injective : Function.Injective fromLabels :=
    fun _ _ eq => signed_axis_points_injective (congrArg Subtype.val eq)
  have surjective : Function.Surjective fromLabels := by
    rintro ⟨p,i,sign,rfl⟩
    exact ⟨(i,sign),rfl⟩
  exact (Equiv.ofBijective _ ⟨injective,surjective⟩).symm

/-- There are exactly six signed axis values. Each has eight lifts, and the
actual development near every such lift has the filled degree-three disk model. -/
theorem spherical_development_axis_branch_fibers :
    Nonempty (AxisValues ≃ Fin 6) ∧
      ∀ (axis : Corner) (sign : Bool),
        Nonempty ({p : CompletedFrameSpace // completedDevelopment p = signedUnit axis sign} ≃ Fin 8) ∧
        ∀ (p : CompletedFrameSpace), completedDevelopment p = signedUnit axis sign →
          IsOpen (capComponent axis sign p) ∧ IsOpen (sphereAxisCap axis sign) ∧
            ∃ (source : capComponent axis sign p ≃ₜ SignedHalfDiamond)
              (target : sphereAxisCap axis sign ≃ₜ SignedHalfDiamond),
              ∀ x, ∃ inTarget : completedDevelopment x.val ∈ sphereAxisCap axis sign,
                target ⟨completedDevelopment x.val,inTarget⟩ = radialConeThree (source x) := by
  refine ⟨⟨axisValuesEquiv.trans ((Fintype.equivFin _).trans (finCongr (by decide)))⟩,?_⟩
  intro axis sign
  refine ⟨spherical_axis_degree axis sign,?_⟩
  intro p atP
  obtain ⟨w,hw⟩ := (axisRepresentative_bijective axis sign).2 ⟨p,atP⟩
  have same := congrArg Subtype.val hw
  change (axisRepresentativePoint axis sign w).val = p at same
  subst p
  obtain ⟨openSource,openTarget,source,target,agree⟩ :=
    actual_filled_development_is_degree_three axis sign w
  refine ⟨openSource,openTarget,source,target,?_⟩
  intro x
  exact ⟨(capDevelopment axis sign w x).property,agree x⟩

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
