/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalSourceCap
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Punctured lifted caps admit continuous radius and twelve-sector angular coordinates. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletedSurface
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalVertexCaps
import Mathlib.Topology.Homeomorph.Quotient

/-! Punctured lifted caps admit continuous radius and twelve-sector angular coordinates. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set
open Set Relation

private abbrev PuncturedQuarterAtlas := Σ _ : Fin 12, PuncturedHalfQuarter
private abbrev PuncturedRadialAtlas := HalfOpenRadius × LinkSectorPoint 12

private noncomputable def puncturedAtlasBySector :
    PuncturedQuarterAtlas ≃ₜ Σ _ : Fin 12, LinkInterval × HalfOpenRadius where
  toFun chart := ⟨chart.1, (punctured_half_quarter_sector chart.2).2,
    (punctured_half_quarter_sector chart.2).1⟩
  invFun chart := ⟨chart.1, punctured_half_quarter_sector.symm (chart.2.2,chart.2.1)⟩
  left_inv chart := by
    obtain ⟨i,q⟩ := chart
    exact congrArg (Sigma.mk i) (punctured_half_quarter_sector.symm_apply_apply q)
  right_inv chart := by
    obtain ⟨i,r,t⟩ := chart
    have exactPair := punctured_half_quarter_sector.apply_symm_apply (t,r)
    exact congrArg (fun uv : HalfOpenRadius × LinkInterval =>
      (⟨i,uv.2,uv.1⟩ : Σ _ : Fin 12, LinkInterval × HalfOpenRadius)) exactPair
  continuous_toFun := by
    apply continuous_sigma
    intro i
    have coord := punctured_half_quarter_sector.continuous
    exact (@continuous_sigmaMk (Fin 12) (fun _ => LinkInterval × HalfOpenRadius) _ i).comp
      ((continuous_snd.comp coord).prodMk (continuous_fst.comp coord))
  continuous_invFun := by
    apply continuous_sigma
    intro i
    exact (@continuous_sigmaMk (Fin 12) (fun _ => PuncturedHalfQuarter) _ i).comp
      (punctured_half_quarter_sector.symm.continuous.comp (continuous_snd.prodMk continuous_fst))

private noncomputable def punctured_quarter_atlas_coordinates :
    PuncturedQuarterAtlas ≃ₜ PuncturedRadialAtlas :=
  let rearrange : (LinkSectorPoint 12 × HalfOpenRadius) ≃ₜ
      (Σ _ : Fin 12, LinkInterval × HalfOpenRadius) := Homeomorph.sigmaProdDistrib
  (puncturedAtlasBySector.trans rearrange.symm).trans
    (Homeomorph.prodComm (LinkSectorPoint 12) HalfOpenRadius)

def puncturedQuarterGlue (a b : PuncturedQuarterAtlas) : Prop :=
  LiftedQuarterGlue ⟨a.1,a.2.val⟩ ⟨b.1,b.2.val⟩

private def halfRadialSide (a b : PuncturedRadialAtlas) : Prop :=
  a.1 = b.1 ∧ JoinLinkEnds 12 a.2 b.2

private theorem quarter_arc_characterization (i j : Fin 12) (q r : HalfQuarterDisk) :
    LiftedQuarterGlue ⟨i,q⟩ ⟨j,r⟩ ↔
      j = i+1 ∧ q.val.val.1 = 0 ∧ r.val.val.2 = 0 ∧ q.val.val.2 = r.val.val.1 := by
  constructor
  · intro related
    cases related
    exact ⟨rfl, ‹q.val.val.1 = 0›, ‹r.val.val.2 = 0›, ‹q.val.val.2 = r.val.val.1›⟩
  · rintro ⟨rfl, first,second,same⟩
    exact LiftedQuarterGlue.consecutive i q r first second same

private theorem angle_arc_characterization (i j : Fin 12) (x y : LinkInterval) :
    JoinLinkEnds 12 ⟨i,x⟩ ⟨j,y⟩ ↔ j = linkSucc i ∧ x = linkFinish ∧ y = linkStart := by
  constructor
  · intro related
    cases related
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact JoinLinkEnds.next i

private theorem angle_finish_iff (q : PuncturedHalfQuarter) :
    (punctured_half_quarter_sector q).2 = linkFinish ↔ q.val.val.val.1 = 0 := by
  have h := (sector_axes_are_endpoints (intermediateQuarter q)).2
  constructor
  · intro eq
    exact h.mp (congrArg Subtype.val eq)
  · intro zero
    exact Subtype.ext (h.mpr zero)

private theorem angle_start_iff (q : PuncturedHalfQuarter) :
    (punctured_half_quarter_sector q).2 = linkStart ↔ q.val.val.val.2 = 0 := by
  have h := (sector_axes_are_endpoints (intermediateQuarter q)).1
  constructor
  · intro eq
    exact h.mp (congrArg Subtype.val eq)
  · intro zero
    exact Subtype.ext (h.mpr zero)

private theorem punctured_quarter_rel_iff (a b : PuncturedQuarterAtlas) :
    puncturedQuarterGlue a b ↔
      halfRadialSide (punctured_quarter_atlas_coordinates a) (punctured_quarter_atlas_coordinates b) := by
  obtain ⟨i,q⟩ := a
  obtain ⟨j,r⟩ := b
  change LiftedQuarterGlue ⟨i,q.val⟩ ⟨j,r.val⟩ ↔
    (punctured_half_quarter_sector q).1 = (punctured_half_quarter_sector r).1 ∧
    JoinLinkEnds 12 ⟨i,(punctured_half_quarter_sector q).2⟩ ⟨j,(punctured_half_quarter_sector r).2⟩
  rw [quarter_arc_characterization,angle_arc_characterization,angle_finish_iff,angle_start_iff]
  have next : linkSucc i = i+1 := rfl
  rw [next]
  constructor
  · rintro ⟨index,u,v,same⟩
    refine ⟨Subtype.ext (Subtype.ext ?_),index,u,v⟩
    change q.val.val.val.1 + q.val.val.val.2 = r.val.val.val.1 + r.val.val.val.2
    rw [u,v,zero_add,add_zero,same]
  · rintro ⟨same,index,u,v⟩
    refine ⟨index,u,v,?_⟩
    have radius := congrArg (fun x : HalfOpenRadius => x.val.val) same
    change q.val.val.val.1 + q.val.val.val.2 = r.val.val.val.1 + r.val.val.val.2 at radius
    rwa [u,v,zero_add,add_zero] at radius

/-- The genuine adjacent quarter-disk relations become angular endpoint
identifications at a fixed radius under the punctured coordinates. -/
private noncomputable def punctured_sector_quotient_coordinates :
    Quot puncturedQuarterGlue ≃ₜ Quot halfRadialSide :=
  Homeomorph.Quot.congr punctured_quarter_atlas_coordinates punctured_quarter_rel_iff

private instance halfRadiusLocallyCompact : LocallyCompactSpace HalfOpenRadius := by
  exact (isOpen_lt (continuous_subtype_val : Continuous (fun r : OpenRadius => r.val))
    continuous_const).locallyCompactSpace

private def halfRadiusAndLink :
    Quot halfRadialSide → HalfOpenRadius × Quot (JoinLinkEnds 12) :=
  Quot.lift (fun x => (x.1,Quot.mk (JoinLinkEnds 12) x.2))
    (fun _ _ glue => Prod.ext glue.1 (Quot.sound glue.2))

private def halfRadiusGlueAt (r : HalfOpenRadius) :
    Quot (JoinLinkEnds 12) → Quot halfRadialSide :=
  Quot.lift (fun t => Quot.mk halfRadialSide (r,t))
    (fun _ _ glue => Quot.sound ⟨rfl,glue⟩)

private noncomputable def halfRadiusAndLinkHomeomorphism :
    Quot halfRadialSide ≃ₜ HalfOpenRadius × Quot (JoinLinkEnds 12) where
  toFun := halfRadiusAndLink
  invFun x := halfRadiusGlueAt x.1 x.2
  left_inv := by
    intro point
    induction point using Quot.inductionOn with | _ a => rfl
  right_inv := by
    rintro ⟨r,angle⟩
    induction angle using Quot.inductionOn with | _ a => rfl
  continuous_toFun := by
    apply continuous_quot_lift
    exact continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)
  continuous_invFun := by
    apply (isQuotientMap_quot_mk (r := JoinLinkEnds 12)).continuous_lift_prod_right
    change Continuous (Quot.mk halfRadialSide)
    exact continuous_quot_mk

/-- The punctured quarter-disk gluing has the product topology of its true
radial interval with the twelve-sector circle. -/
noncomputable def punctured_quarters_half_cylinder :
    Quot puncturedQuarterGlue ≃ₜ HalfOpenRadius × AddCircle (12 : ℝ) :=
  (punctured_sector_quotient_coordinates.trans halfRadiusAndLinkHomeomorphism).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (glued_link_circle_homeomorphism (by decide : 0 < 12)))

private def rawQuarterRadius (q : liftedQuarterMapSource) : ℝ :=
  q.2.val.val.1 + q.2.val.val.2

private theorem raw_quarter_radius_glue (a b : liftedQuarterMapSource) (edge : LiftedQuarterGlue a b) :
    rawQuarterRadius a = rawQuarterRadius b := by
  cases edge with
  | consecutive i x y u v r =>
    change x.val.val.1 + x.val.val.2 = y.val.val.1 + y.val.val.2
    rw [u,v,zero_add,add_zero,r]

def quarterModelRadius : Quot LiftedQuarterGlue → ℝ :=
  Quot.lift rawQuarterRadius raw_quarter_radius_glue

private theorem continuous_halfQuarterRadius :
    Continuous (fun q : HalfQuarterDisk => q.val.val.1 + q.val.val.2) := by
  have both : Continuous (fun q : HalfQuarterDisk => q.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_fst.comp both).add (continuous_snd.comp both)

theorem continuous_quarterModelRadius : Continuous quarterModelRadius := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  exact continuous_halfQuarterRadius

def quarterWithoutApex : Set (Quot LiftedQuarterGlue) :=
  {q | 0 < quarterModelRadius q}

private theorem open_quarterWithoutApex : IsOpen quarterWithoutApex :=
  isOpen_lt continuous_const continuous_quarterModelRadius

private def puncturedRaw (q : PuncturedQuarterAtlas) : liftedQuarterMapSource := ⟨q.1,q.2.val⟩

private theorem raw_punctured_positive (q : PuncturedQuarterAtlas) :
    0 < rawQuarterRadius (puncturedRaw q) := q.2.property

private theorem lift_quarter_chain {x y : liftedQuarterMapSource}
    (h : Relation.EqvGen LiftedQuarterGlue x y) :
    ∀ (iox : 0 < rawQuarterRadius x) (ioy : 0 < rawQuarterRadius y),
      Relation.EqvGen puncturedQuarterGlue
        ⟨x.1, ⟨x.2,iox⟩⟩ ⟨y.1, ⟨y.2,ioy⟩⟩ := by
  induction h with
  | rel first last step =>
    intro hx hy
    exact .rel _ _ step
  | refl first =>
    intro hx hy
    exact .refl _
  | symm first last _ inductionHypothesis =>
    intro hy hx
    exact .symm _ _ (inductionHypothesis hx hy)
  | trans first middle last left _ firstPath lastPath =>
    intro hx hz
    have equal := congrArg quarterModelRadius (Quot.eqvGen_sound left)
    change rawQuarterRadius first = rawQuarterRadius middle at equal
    have mid : 0 < rawQuarterRadius middle := equal ▸ hx
    exact .trans _ _ _ (firstPath hx mid) (lastPath mid hz)

private def puncturedModelToFilled : Quot puncturedQuarterGlue → quarterWithoutApex :=
  Quot.lift (fun q => ⟨Quot.mk LiftedQuarterGlue (puncturedRaw q),raw_punctured_positive q⟩)
    (fun _ _ step => Subtype.ext (Quot.sound step))

private theorem punctured_model_bijective : Function.Bijective puncturedModelToFilled := by
  constructor
  · intro a b same
    induction a using Quot.inductionOn with
    | h p =>
      induction b using Quot.inductionOn with
      | h q =>
        have rel := Quot.eqvGen_exact (congrArg Subtype.val same)
        have lifted := lift_quarter_chain rel p.2.property q.2.property
        exact Quot.eqvGen_sound lifted
  · rintro ⟨z,positive⟩
    induction z using Quot.inductionOn with
    | h p => exact ⟨Quot.mk puncturedQuarterGlue ⟨p.1,⟨p.2,positive⟩⟩, rfl⟩

private theorem continuous_puncturedRaw : Continuous puncturedRaw := by
  apply continuous_sigma
  intro i
  exact (@continuous_sigmaMk (Fin 12) (fun _ => HalfQuarterDisk) _ i).comp continuous_subtype_val

private theorem puncturedRaw_open_map : IsOpenMap puncturedRaw := by
  have positiveOpen : IsOpen ({q : HalfQuarterDisk | 0 < q.val.val.1 + q.val.val.2} : Set HalfQuarterDisk) :=
    isOpen_lt continuous_const continuous_halfQuarterRadius
  intro U openU
  let includeMap (i : Fin 12) := fun q : PuncturedHalfQuarter => (⟨i,q.val⟩ : liftedQuarterMapSource)
  let states (i : Fin 12) := (fun q : PuncturedHalfQuarter => (⟨i,q⟩ : PuncturedQuarterAtlas)) ⁻¹' U
  have union : puncturedRaw '' U = ⋃ i : Fin 12, includeMap i '' states i := by
    ext pt
    constructor
    · rintro ⟨⟨i,q⟩,included,rfl⟩
      exact Set.mem_iUnion.2 ⟨i,q,included,rfl⟩
    · intro included
      obtain ⟨i,q,h,rfl⟩ := Set.mem_iUnion.1 included
      exact ⟨⟨i,q⟩,h,rfl⟩
  rw [union]
  apply isOpen_iUnion
  intro i
  have inside : IsOpen (states i) :=
    openU.preimage (@continuous_sigmaMk (Fin 12) (fun _ => PuncturedHalfQuarter) _ i)
  have emb : IsOpenMap (includeMap i) :=
    (@isOpenMap_sigmaMk (Fin 12) (fun _ => HalfQuarterDisk) _ i).comp
      positiveOpen.isOpenEmbedding_subtypeVal.isOpenMap
  exact emb _ inside

private theorem punctured_model_quotient : Topology.IsQuotientMap puncturedModelToFilled := by
  let preimage := (Quot.mk LiftedQuarterGlue) ⁻¹' quarterWithoutApex
  have mem (q : PuncturedQuarterAtlas) : puncturedRaw q ∈ preimage := q.2.property
  let raw := preimage.codRestrict puncturedRaw mem
  have onto : Function.Surjective raw := by
    rintro ⟨⟨i,q⟩,positive⟩
    exact ⟨⟨i,⟨q,positive⟩⟩,rfl⟩
  have bottom : Topology.IsQuotientMap raw :=
    (puncturedRaw_open_map.codRestrict mem).isQuotientMap (continuous_puncturedRaw.subtype_mk mem) onto
  have top : Topology.IsQuotientMap (quarterWithoutApex.restrictPreimage (Quot.mk LiftedQuarterGlue)) :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen open_quarterWithoutApex
  exact Topology.IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quot_mk (top.comp bottom)

noncomputable def punctured_model_to_open_cap :
    Quot puncturedQuarterGlue ≃ₜ quarterWithoutApex := by
  let eq := Equiv.ofBijective puncturedModelToFilled punctured_model_bijective
  refine ⟨eq,punctured_model_quotient.continuous,?_⟩
  apply punctured_model_quotient.continuous_iff.mpr
  convert continuous_id using 1
  funext x
  exact eq.symm_apply_apply x

private theorem transverse_radius_is_local (axis : Corner) (chart : ReachableChart)
    (x : PositiveOctant) :
    transverseRadius axis (inSphere chart x) = localTransverseRadius (chartAxisCorner axis chart) x := by
  let p := chart.val.2.1
  let t := chart.val.2.2
  let j := chartAxisCorner axis chart
  unfold transverseRadius localTransverseRadius
  rw [← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro k _
  have center : (p k = axis) ↔ k = j := (p.eq_symm_apply).symm
  rw [if_congr center rfl rfl]
  change (if k = j then 0 else
    |signValue (t (p.symm (p k))) * x.val (p.symm (p k))|) = _
  rw [Equiv.symm_apply_apply,abs_mul,abs_signValue,one_mul,abs_of_nonneg (x.property.2 k)]

/-- Along each actual sector in the cap the developed map preserves the
sum of the absolute transverse coordinates. -/
theorem actual_quarter_preserves_radius (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : HalfQuarterDisk) :
    transverseRadius axis (completedDevelopment (mapLiftedQuarter axis sign w i q).val) =
      q.val.val.1 + q.val.val.2 := by
  let chart := chosenRootChart w.1 w.2.val i
  let point := chosenQuarterPoint w.1 i q
  let p := orientedLinkCoordinates w.1 (linkSlotAt i)
  change transverseRadius axis (inSphere chart point.val.val) = _
  rw [transverse_radius_is_local, (chosen_chart_coordinates axis sign w i).1]
  rw [local_radius_eq_chart_sum p (linkCornerAt w.1 i) (oriented_link_coordinate_center w.1 (linkSlotAt i))]
  have ⟨first,second⟩ := chosenQuarterPoint_coordinates w.1 i q
  rw [first,second]

abbrev LiftedPuncturedCap (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :=
  {x : capComponent axis sign (axisRepresentativePoint axis sign w).val //
    0 < transverseRadius axis (completedDevelopment x.val)}

theorem coordinate_radius_agrees (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (modelPoint : Quot LiftedQuarterGlue) :
    transverseRadius axis
      (completedDevelopment (quarter_link_cap_homeomorphism axis sign w modelPoint).val) =
      quarterModelRadius modelPoint := by
  induction modelPoint using Quot.inductionOn with
  | h q =>
    exact actual_quarter_preserves_radius axis sign w q.1 q.2

/-- The actual open neighborhood of a filled point, with that point removed,
is a cylinder whose radius is the sum of the absolute transverse coordinates. -/
noncomputable def punctured_lifted_cap_coordinates (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) :
    LiftedPuncturedCap axis sign w ≃ₜ HalfOpenRadius × AddCircle (12 : ℝ) := by
  let h := quarter_link_cap_homeomorphism axis sign w
  let outside : Set (capComponent axis sign (axisRepresentativePoint axis sign w).val) :=
    {x | 0 < transverseRadius axis (completedDevelopment x.val)}
  have image : h '' quarterWithoutApex = outside := by
    ext x
    constructor
    · rintro ⟨q,positive,rfl⟩
      change 0 < transverseRadius axis (completedDevelopment (h q).val)
      rw [coordinate_radius_agrees axis sign w q]
      exact positive
    · intro positive
      refine ⟨h.symm x,?_,h.apply_symm_apply x⟩
      change 0 < quarterModelRadius (h.symm x)
      rw [← coordinate_radius_agrees axis sign w (h.symm x)]
      change 0 < transverseRadius axis (completedDevelopment (h (h.symm x)).val)
      rw [h.apply_symm_apply]
      exact positive
  let lift : quarterWithoutApex ≃ₜ outside :=
    (h.isEmbedding.homeomorphImage quarterWithoutApex).trans (Homeomorph.setCongr image)
  exact lift.symm.trans
    (punctured_model_to_open_cap.symm.trans punctured_quarters_half_cylinder)

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
