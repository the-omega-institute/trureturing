/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalActualSurfaceAtlas
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Regular and branched neighborhoods give a second-countable surface atlas. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalSurfaceCells
import Mathlib.Geometry.Manifold.Instances.Sphere

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set Metric Topology

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)
private abbrev StandardSphere := sphere (0 : EuclideanSpace ℝ Corner) 1

private noncomputable def unit_sphere_comparison : UnitSphere ≃ₜ StandardSphere := by
  let e : (Corner → ℝ) ≃ₜ EuclideanSpace ℝ Corner := (PiLp.homeomorph 2 fun _ : Corner => ℝ).symm
  have image : e '' {v | isUnit v} = StandardSphere := by
    ext x
    constructor
    · rintro ⟨coordinate,unit,rfl⟩
      have square := EuclideanSpace.real_norm_sq_eq (e coordinate)
      change ‖e coordinate‖^2 = ∑ i : Corner, coordinate i ^ 2 at square
      change (∑ i : Corner, coordinate i ^ 2) = 1 at unit
      rw [unit] at square
      have norm_one : ‖e coordinate‖ = 1 := by
        nlinarith [norm_nonneg (e coordinate)]
      change e coordinate ∈ sphere 0 1
      rwa [mem_sphere,dist_zero_right]
    · intro sphere
      refine ⟨e.symm x,?_,e.apply_symm_apply _⟩
      change x ∈ Metric.sphere 0 1 at sphere
      rw [mem_sphere,dist_zero_right] at sphere
      have square := EuclideanSpace.real_norm_sq_eq x
      change ‖x‖ ^ 2 = ∑ i : Corner, e.symm x i ^ 2 at square
      change (∑ i : Corner, e.symm x i ^ 2) = 1
      rw [← square,sphere,one_pow]
  exact (e.isEmbedding.homeomorphImage {v | isUnit v}).trans (Homeomorph.setCongr image)

private def openDiamond : Set (ℝ × ℝ) := {p | |p.1| + |p.2| < (1/2 : ℝ)}

private theorem open_diamond : IsOpen openDiamond :=
  isOpen_lt (continuous_fst.abs.add continuous_snd.abs) continuous_const

private noncomputable def pair_plane : (ℝ × ℝ) ≃ₜ EuclideanPlane :=
  (Homeomorph.finTwoArrow (X := ℝ)).symm.trans (PiLp.homeomorph 2 fun _ : Fin 2 => ℝ).symm

private theorem vertex_in_its_cap (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    (axisRepresentativePoint axis sign w).val ∈ capComponent axis sign
      (axisRepresentativePoint axis sign w).val := by
  let apex := Quot.mk LiftedQuarterGlue ⟨0,quarterApex⟩
  let h := quarter_link_cap_homeomorphism axis sign w
  have center : (h apex).val = (axisRepresentativePoint axis sign w).val :=
    quarter_apex_maps_to_center axis sign w 0
  have member := (h apex).property
  change (h apex).val ∈ capComponent axis sign (axisRepresentativePoint axis sign w).val at member
  rwa [center] at member

private theorem chart_trans_full_source {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (first : OpenPartialHomeomorph X Y) (next : OpenPartialHomeomorph Y Z)
    (full : next.source = univ) : (first.trans next).source = first.source := by
  rw [OpenPartialHomeomorph.trans_source,full,preimage_univ,inter_univ]

private theorem vertex_has_open_chart (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    ∃ e : OpenPartialHomeomorph CompletedFrameSpace EuclideanPlane,
      (axisRepresentativePoint axis sign w).val ∈ e.source := by
  let U : TopologicalSpace.Opens CompletedFrameSpace :=
    ⟨capComponent axis sign (axisRepresentativePoint axis sign w).val,open_capComponent axis sign _⟩
  let V : TopologicalSpace.Opens (ℝ × ℝ) := ⟨openDiamond,open_diamond⟩
  let p : U := ⟨_,vertex_in_its_cap axis sign w⟩
  let d : V := ⟨(0,0),by change |(0 : ℝ)| + |(0 : ℝ)| < 1/2; norm_num⟩
  let atlasToCap := (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).symm
  let capToDiamond : U ≃ₜ V :=
    (quarter_link_cap_homeomorphism axis sign w).symm.trans filled_quarter_diamond
  let diamondIncl := V.openPartialHomeomorphSubtypeCoe ⟨d⟩
  let base := atlasToCap.trans capToDiamond.toOpenPartialHomeomorph
  let composed := (base.trans diamondIncl).trans pair_plane.toOpenPartialHomeomorph
  refine ⟨composed,?_⟩
  have sourceEq : composed.source = U := calc
    _ = (base.trans diamondIncl).source :=
      chart_trans_full_source _ _ (Homeomorph.toOpenPartialHomeomorph_source _)
    _ = base.source :=
      chart_trans_full_source _ _ (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source _ _)
    _ = atlasToCap.source :=
      chart_trans_full_source _ _ (Homeomorph.toOpenPartialHomeomorph_source _)
    _ = U := TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target U ⟨p⟩
  exact sourceEq ▸ p.property

private theorem every_point_has_surface_chart (p : CompletedFrameSpace) :
    ∃ e : OpenPartialHomeomorph CompletedFrameSpace EuclideanPlane, p ∈ e.source := by
  classical
  by_cases regular : completedDevelopment p ∈ regularSphere
  · obtain ⟨localMap,inside,equals⟩ := completed_development_regular_local p regular
    let unitMap := unit_sphere_comparison.toOpenPartialHomeomorph
    let chart := ChartedSpace.chartAt (H := EuclideanPlane) (unit_sphere_comparison (localMap p))
    refine ⟨(localMap.trans unitMap).trans chart,?_⟩
    have insideChart : unit_sphere_comparison (localMap p) ∈ chart.source :=
      ChartedSpace.mem_chart_source _
    simp [inside,unitMap,insideChart]
  · change ¬ ∀ axis sign, completedDevelopment p ≠ signedUnit axis sign at regular
    push Not at regular
    obtain ⟨axis,sign,image⟩ := regular
    obtain ⟨w,same⟩ := (axisRepresentative_bijective axis sign).2 ⟨p,image⟩
    have atP : (axisRepresentativePoint axis sign w).val = p := congrArg Subtype.val same
    exact atP ▸ vertex_has_open_chart axis sign w

/-- The actual completed octant gluing is a compact, path-connected,
Hausdorff topological surface without boundary. -/
theorem actual_completed_development_is_closed_surface :
    CompactSpace CompletedFrameSpace ∧ T2Space CompletedFrameSpace ∧
    PathConnectedSpace CompletedFrameSpace ∧ SecondCountableTopology CompletedFrameSpace ∧
    Nonempty (ChartedSpace EuclideanPlane CompletedFrameSpace) := by
  classical
  let charts := fun p => Classical.choose (every_point_has_surface_chart p)
  let : CompactSpace CompletedFrameSpace := completed_frame_compact
  let : ChartedSpace EuclideanPlane CompletedFrameSpace :=
    { atlas := range charts
      chartAt := charts
      mem_chart_source := fun x => Classical.choose_spec (every_point_has_surface_chart x)
      chart_mem_atlas := fun x => ⟨x,rfl⟩ }
  exact ⟨inferInstance,completed_development_hausdorff positive_octant_compact,
    completed_spherical_development_path_connected,
    ChartedSpace.secondCountable_of_sigmaCompact EuclideanPlane CompletedFrameSpace,⟨inferInstance⟩⟩

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
