/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleCapCoordinates
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The twelve lifted and six base quarters give the local degree-two disk map. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleCapGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Relation Set
open Set
open Set Filter
open Set Relation
open scoped Topology

private abbrev PuncturedBaseQuarterAtlas := Fin 6 × PuncturedHalfQuarter

private def BasePuncturedGlue (a b : PuncturedBaseQuarterAtlas) : Prop :=
  BaseQuarterGlue (a.1,a.2.val) (b.1,b.2.val)

private theorem base_quarter_glue_iff (i j : Fin 6) (x y : HalfQuarterDisk) :
    BaseQuarterGlue (i,x) (j,y) ↔
      j = i+1 ∧ x.val.val.1 = 0 ∧ y.val.val.2 = 0 ∧ x.val.val.2 = y.val.val.1 := by
  constructor
  · intro same
    cases same
    exact ⟨rfl,‹x.val.val.1 = 0›,‹y.val.val.2 = 0›,‹x.val.val.2 = y.val.val.1›⟩
  · rintro ⟨rfl,first,second,radius⟩
    exact BaseQuarterGlue.consecutive i x y first second radius

private theorem base_link_glue_iff (i j : Fin 6) (s t : LinkInterval) :
    JoinLinkEnds 6 ⟨i,s⟩ ⟨j,t⟩ ↔ j = linkSucc i ∧ s = linkFinish ∧ t = linkStart := by
  constructor
  · intro h
    cases h
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact JoinLinkEnds.next i

private theorem base_angle_finish (q : PuncturedHalfQuarter) :
    (punctured_half_quarter_sector q).2 = linkFinish ↔ q.val.val.val.1 = 0 := by
  have h := (sector_axes_are_endpoints (intermediateQuarter q)).2
  exact ⟨fun eq => h.mp (congrArg Subtype.val eq),fun zero => Subtype.ext (h.mpr zero)⟩

private theorem base_angle_start (q : PuncturedHalfQuarter) :
    (punctured_half_quarter_sector q).2 = linkStart ↔ q.val.val.val.2 = 0 := by
  have h := (sector_axes_are_endpoints (intermediateQuarter q)).1
  exact ⟨fun eq => h.mp (congrArg Subtype.val eq),fun zero => Subtype.ext (h.mpr zero)⟩

private abbrev BaseRadialAtlas := HalfOpenRadius × (Σ _ : Fin 6, LinkInterval)

private noncomputable def baseRadialAtlasCoordinates : PuncturedBaseQuarterAtlas ≃ₜ BaseRadialAtlas where
  toFun x := ((punctured_half_quarter_sector x.2).1,⟨x.1,(punctured_half_quarter_sector x.2).2⟩)
  invFun x := (x.2.1,punctured_half_quarter_sector.symm (x.1,x.2.2))
  left_inv := by
    rintro ⟨i,q⟩
    exact Prod.ext rfl (punctured_half_quarter_sector.symm_apply_apply q)
  right_inv := by
    rintro ⟨r,i,t⟩
    have checked := punctured_half_quarter_sector.apply_symm_apply (r,t)
    exact congrArg (fun rt : HalfOpenRadius × LinkInterval =>
      (rt.1,⟨i,rt.2⟩) : (HalfOpenRadius × LinkInterval) → BaseRadialAtlas) checked
  continuous_toFun := by
    change Continuous (fun x : PuncturedBaseQuarterAtlas =>
      (((punctured_half_quarter_sector x.2).1,⟨x.1,(punctured_half_quarter_sector x.2).2⟩) : BaseRadialAtlas))
    apply continuous_prod_of_discrete_left.mpr
    intro i
    have c := punctured_half_quarter_sector.continuous
    exact (continuous_fst.comp c).prodMk
      ((@continuous_sigmaMk (Fin 6) (fun _ => LinkInterval) _ i).comp (continuous_snd.comp c))
  continuous_invFun := by
    have sigmaIndex : Continuous (fun x : Σ _ : Fin 6, LinkInterval => x.1) :=
      continuous_sigma fun _ => continuous_const
    have sigmaAngle : Continuous (fun x : Σ _ : Fin 6, LinkInterval => x.2) :=
      continuous_sigma fun _ => continuous_id
    have index : Continuous (fun x : BaseRadialAtlas => x.2.1) := sigmaIndex.comp continuous_snd
    have angle : Continuous (fun x : BaseRadialAtlas => x.2.2) := sigmaAngle.comp continuous_snd
    exact index.prodMk (punctured_half_quarter_sector.symm.continuous.comp
      (continuous_fst.prodMk angle))

private def BaseRadialGlue (a b : BaseRadialAtlas) : Prop :=
  a.1 = b.1 ∧ JoinLinkEnds 6 a.2 b.2

private theorem base_radial_atlas_charts_glue (a b : PuncturedBaseQuarterAtlas) :
    BasePuncturedGlue a b ↔ BaseRadialGlue (baseRadialAtlasCoordinates a) (baseRadialAtlasCoordinates b) := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  change BaseQuarterGlue (i,x.val) (j,y.val) ↔
    (punctured_half_quarter_sector x).1 = (punctured_half_quarter_sector y).1 ∧
      JoinLinkEnds 6 ⟨i,(punctured_half_quarter_sector x).2⟩ ⟨j,(punctured_half_quarter_sector y).2⟩
  rw [base_quarter_glue_iff,base_link_glue_iff,base_angle_finish,base_angle_start]
  rw [show linkSucc i = i+1 from rfl]
  constructor
  · rintro ⟨ij,first,second,radius⟩
    refine ⟨Subtype.ext (Subtype.ext ?_),ij,first,second⟩
    change x.val.val.val.1 + x.val.val.val.2 = y.val.val.val.1 + y.val.val.val.2
    rw [first,second,zero_add,add_zero,radius]
  · rintro ⟨rad,ij,first,second⟩
    refine ⟨ij,first,second,?_⟩
    have eq := congrArg (fun r : HalfOpenRadius => r.val.val) rad
    change x.val.val.val.1 + x.val.val.val.2 = y.val.val.val.1 + y.val.val.val.2 at eq
    rwa [first,second,zero_add,add_zero] at eq

private def baseRadialLink : Quot BaseRadialGlue → HalfOpenRadius × Quot (JoinLinkEnds 6) :=
  Quot.lift (fun x => (x.1,Quot.mk (JoinLinkEnds 6) x.2))
    (fun _ _ glue => Prod.ext glue.1 (Quot.sound glue.2))

private def baseGlueAtRadius (r : HalfOpenRadius) : Quot (JoinLinkEnds 6) → Quot BaseRadialGlue :=
  Quot.lift (fun t => Quot.mk BaseRadialGlue (r,t))
    (fun _ _ glue => Quot.sound ⟨rfl,glue⟩)

private noncomputable def baseRadialLinkHomeomorphism :
    Quot BaseRadialGlue ≃ₜ HalfOpenRadius × Quot (JoinLinkEnds 6) where
  toFun := baseRadialLink
  invFun x := baseGlueAtRadius x.1 x.2
  left_inv x := by
    induction x using Quot.inductionOn with | _ a => rfl
  right_inv x := by
    obtain ⟨r,t⟩ := x
    induction t using Quot.inductionOn with | _ a => rfl
  continuous_toFun := by
    apply continuous_quot_lift
    exact continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)
  continuous_invFun := by
    let _ : LocallyCompactSpace HalfOpenRadius :=
      (isOpen_lt (continuous_subtype_val : Continuous (fun r : OpenRadius => r.val))
        continuous_const).locallyCompactSpace
    apply (isQuotientMap_quot_mk (r := JoinLinkEnds 6)).continuous_lift_prod_right
    change Continuous (Quot.mk BaseRadialGlue)
    exact continuous_quot_mk

/-- The punctured six-quarter model of the Klein-bottle cap has its natural
radius and angular period six. -/
private noncomputable def punctured_base_quarter_cylinder :
    Quot BasePuncturedGlue ≃ₜ HalfOpenRadius × AddCircle (6 : ℝ) :=
  ((Homeomorph.Quot.congr baseRadialAtlasCoordinates base_radial_atlas_charts_glue).trans
    baseRadialLinkHomeomorphism).trans (Homeomorph.prodCongr (Homeomorph.refl _)
      (glued_link_circle_homeomorphism (by decide : 0 < 6)))

private def baseQuarterRadiusRaw (q : Fin 6 × HalfQuarterDisk) : ℝ :=
  q.2.val.val.1 + q.2.val.val.2

private theorem base_quarter_radius_glues (a b : Fin 6 × HalfQuarterDisk)
    (side : BaseQuarterGlue a b) :
    baseQuarterRadiusRaw a = baseQuarterRadiusRaw b := by
  cases side with
  | consecutive i x y u v r =>
    change x.val.val.1 + x.val.val.2 = y.val.val.1 + y.val.val.2
    rw [u,v,zero_add,add_zero,r]

private def baseModelRadius : Quot BaseQuarterGlue → ℝ :=
  Quot.lift baseQuarterRadiusRaw base_quarter_radius_glues

private theorem base_model_radius_continuous : Continuous baseModelRadius := by
  apply continuous_quot_lift
  have coords : Continuous (fun q : HalfQuarterDisk => q.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_fst.comp coords).add (continuous_snd.comp coords)).comp continuous_snd

private def BaseModelWithoutApex : Set (Quot BaseQuarterGlue) :=
  {x | 0 < baseModelRadius x}

private theorem base_model_without_apex_open : IsOpen BaseModelWithoutApex :=
  isOpen_lt continuous_const base_model_radius_continuous

private def baseForgetPuncture (q : PuncturedBaseQuarterAtlas) : Fin 6 × HalfQuarterDisk :=
  (q.1, q.2.val)

private def basePuncturedModelToFilled : Quot BasePuncturedGlue → BaseModelWithoutApex :=
  Quot.lift (fun q => ⟨Quot.mk BaseQuarterGlue (baseForgetPuncture q),q.2.property⟩)
    (fun _ _ glue => Subtype.ext (Quot.sound glue))

private theorem base_punctured_chains {x y : Fin 6 × HalfQuarterDisk}
    (h : EqvGen BaseQuarterGlue x y) :
    ∀ (hx : 0 < baseQuarterRadiusRaw x) (hy : 0 < baseQuarterRadiusRaw y),
      EqvGen BasePuncturedGlue (x.1,⟨x.2,hx⟩) (y.1,⟨y.2,hy⟩) := by
  induction h with
  | rel first last step =>
    intros
    exact .rel _ _ step
  | refl point =>
    intros
    exact .refl _
  | symm first last _ recurse =>
    intro hx hy
    exact .symm _ _ (recurse hy hx)
  | trans first middle last before _ firstPath lastPath =>
    intro hx hz
    have same := congrArg baseModelRadius (Quot.eqvGen_sound before)
    change baseQuarterRadiusRaw first = baseQuarterRadiusRaw middle at same
    have mid : 0 < baseQuarterRadiusRaw middle := same ▸ hx
    exact .trans _ _ _ (firstPath hx mid) (lastPath mid hz)

private theorem base_punctured_model_bijective : Function.Bijective basePuncturedModelToFilled := by
  constructor
  · intro x y same
    induction x using Quot.inductionOn with | _ x =>
    induction y using Quot.inductionOn with | _ y =>
    have points : Quot.mk BaseQuarterGlue (baseForgetPuncture x) =
        Quot.mk BaseQuarterGlue (baseForgetPuncture y) := congrArg Subtype.val same
    exact Quot.eqvGen_sound (base_punctured_chains (Quot.eqvGen_exact points) x.2.property y.2.property)
  · rintro ⟨x,positive⟩
    induction x using Quot.inductionOn with
    | _ x => exact ⟨Quot.mk BasePuncturedGlue (x.1,⟨x.2,positive⟩),rfl⟩

private theorem base_punctured_model_quotient : Topology.IsQuotientMap basePuncturedModelToFilled := by
  let source := (Quot.mk BaseQuarterGlue) ⁻¹' BaseModelWithoutApex
  have mem (x : PuncturedBaseQuarterAtlas) : baseForgetPuncture x ∈ source := x.2.property
  let raw := source.codRestrict baseForgetPuncture mem
  have onto : Function.Surjective raw := by
    rintro ⟨x,pos⟩
    exact ⟨(x.1,⟨x.2,pos⟩),rfl⟩
  have cont : Continuous baseForgetPuncture :=
    Continuous.prodMap continuous_id continuous_subtype_val
  have openMap : IsOpenMap baseForgetPuncture := by
    have coords : Continuous (fun q : HalfQuarterDisk => q.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have openPositive : IsOpen ({q : HalfQuarterDisk | 0 < q.val.val.1 + q.val.val.2} : Set HalfQuarterDisk) :=
      isOpen_lt continuous_const ((continuous_fst.comp coords).add (continuous_snd.comp coords))
    exact IsOpenMap.id.prodMap openPositive.isOpenEmbedding_subtypeVal.isOpenMap
  have before : Topology.IsQuotientMap raw :=
    (openMap.codRestrict mem).isQuotientMap (cont.subtype_mk mem) onto
  have after : Topology.IsQuotientMap (BaseModelWithoutApex.restrictPreimage (Quot.mk BaseQuarterGlue)) :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen base_model_without_apex_open
  exact Topology.IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quot_mk (after.comp before)

private noncomputable def base_punctured_model_into_cap : Quot BasePuncturedGlue ≃ₜ BaseModelWithoutApex := by
  let equiv := Equiv.ofBijective _ base_punctured_model_bijective
  refine ⟨equiv,base_punctured_model_quotient.continuous,?_⟩
  apply base_punctured_model_quotient.continuous_iff.mpr
  convert continuous_id using 1
  funext x
  exact equiv.symm_apply_apply x

private theorem base_cap_radius_agrees (v : Vertex) (q : Quot BaseQuarterGlue) :
    baseRadius v (base_quarter_cap_homeomorphism v q).val = baseModelRadius q := by
  induction q using Quot.inductionOn with
  | _ q =>
    obtain ⟨i,q⟩ := q
    let p := orientedLinkCoordinates v i
    change baseRadius v (Quot.mk BaseGlue (baseQuarterChart v (i,q))) = q.val.val.1 + q.val.val.2
    rw [radius_in_base_chart v _ _ (base_corner_vertex v i)]
    rw [local_radius_eq_chart_sum p _ (oriented_link_coordinate_center v i)]
    obtain ⟨a,b⟩ := base_quarter_coordinates v i q
    change (baseQuarterPoint v i q).val.val.val (p 1) +
      (baseQuarterPoint v i q).val.val.val (p 2) = _
    rw [a,b]

private abbrev ActualBasePuncturedCap (v : Vertex) :=
  {p : baseCap v // 0 < baseRadius v p.val}

private noncomputable def base_punctured_model_to_actual (v : Vertex) :
    BaseModelWithoutApex ≃ₜ ActualBasePuncturedCap v := by
  let h := base_quarter_cap_homeomorphism v
  let outside : Set (baseCap v) := {x | 0 < baseRadius v x.val}
  have image : h '' BaseModelWithoutApex = outside := by
    ext x
    constructor
    · rintro ⟨q,positive,rfl⟩
      change 0 < baseRadius v (h q).val
      rw [base_cap_radius_agrees]
      exact positive
    · intro positive
      refine ⟨h.symm x,?_,h.apply_symm_apply x⟩
      change 0 < baseModelRadius (h.symm x)
      rw [← base_cap_radius_agrees]
      change 0 < baseRadius v (h (h.symm x)).val
      rwa [h.apply_symm_apply]
  exact (h.isEmbedding.homeomorphImage BaseModelWithoutApex).trans (Homeomorph.setCongr image)

private noncomputable def actual_base_punctured_coordinates (v : Vertex) :
    ActualBasePuncturedCap v ≃ₜ HalfOpenRadius × AddCircle (6 : ℝ) :=
  ((base_punctured_model_to_actual v).symm.trans base_punctured_model_into_cap.symm).trans
    punctured_base_quarter_cylinder

private noncomputable def actualBaseLiftOfQuarter (v : Vertex) (i : Fin 6) (q : PuncturedHalfQuarter) :
    ActualBasePuncturedCap v :=
  base_punctured_model_to_actual v (base_punctured_model_into_cap (Quot.mk BasePuncturedGlue (i,q)))

private theorem actual_base_coordinates_on_quarter (v : Vertex) (i : Fin 6) (q : PuncturedHalfQuarter) :
    actual_base_punctured_coordinates v (actualBaseLiftOfQuarter v i q) =
      ((punctured_half_quarter_sector q).1,
        (↑((i.val : ℝ)+(punctured_half_quarter_sector q).2.val) : AddCircle (6 : ℝ))) := by
  unfold actual_base_punctured_coordinates actualBaseLiftOfQuarter
  simp only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

private theorem actual_base_lift_quarter_projection (v : Vertex) (i : Fin 6) (q : PuncturedHalfQuarter) :
    (actualBaseLiftOfQuarter v i q).val.val = baseQuarterMap v (Quot.mk BaseQuarterGlue (i,q.val)) := rfl

private theorem lifted_quarter_projects_to_punctured_cap (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (x : LiftedPuncturedCap axis sign w) :
    ∃ y : ActualBasePuncturedCap w.1, y.val.val = baseOctantProjection x.val.val := by
  obtain ⟨i,q,rfl⟩ := quarter_representatives_cover_punctured_lift axis sign w x
  exact ⟨actualBaseLiftOfQuarter w.1 (linkSlotAt i) q,
    (actual_base_lift_quarter_projection w.1 (linkSlotAt i) q).trans
      (actual_projection_on_branch_quarter axis sign w i q.val).symm⟩

private noncomputable def projectionOnPuncturedCap (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (x : LiftedPuncturedCap axis sign w) :
    ActualBasePuncturedCap w.1 :=
  Classical.choose (lifted_quarter_projects_to_punctured_cap axis sign w x)

private theorem projected_punctured_cap_val (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (x : LiftedPuncturedCap axis sign w) :
    (projectionOnPuncturedCap axis sign w x).val.val = baseOctantProjection x.val.val :=
  Classical.choose_spec (lifted_quarter_projects_to_punctured_cap axis sign w x)

private theorem base_sector_residue_angle (i : Fin 12) (t : LinkInterval) :
    (↑(((linkSlotAt i).val : ℝ)+t.val) : AddCircle (6 : ℝ)) =
      wrapLink 6 (↑((i.val : ℝ)+t.val) : AddCircle (12 : ℝ)) := by
  have pointwise := exact_link_map_commutes (degree := 2) (by decide : 0 < 6) (by decide)
    (Quot.mk (JoinLinkEnds 12) ⟨i,t⟩)
  change (↑(((linkSlotAt i).val : ℝ)+t.val) : AddCircle ((6 : ℕ) : ℝ)) =
    wrapLink ((6 : ℕ) : ℝ) (↑((i.val : ℝ)+t.val) : AddCircle ((12 : ℕ) : ℝ)) at pointwise
  simpa only [Nat.cast_ofNat] using pointwise

private def capModelToBase : Quot LiftedQuarterGlue → Quot BaseQuarterGlue :=
  Quot.map (fun p : liftedQuarterMapSource => (linkSlotAt p.1,p.2)) (by
    intro a b side
    cases side with
    | consecutive i x y out incoming radius =>
      change BaseQuarterGlue (linkSlotAt i,x) (linkSlotAt (i+1),y)
      rw [linkSlotAt_succ]
      exact BaseQuarterGlue.consecutive _ _ _ out incoming radius)

private theorem model_to_base_preserves_radius (x : Quot LiftedQuarterGlue) :
    baseModelRadius (capModelToBase x) = quarterModelRadius x := by
  induction x using Quot.inductionOn with | _ x => rfl

def baseFilledApex : Quot BaseQuarterGlue := Quot.mk BaseQuarterGlue (0,quarterApex)

theorem base_model_apex_identifies (i : Fin 6) :
    Quot.mk BaseQuarterGlue (i,quarterApex) = baseFilledApex := by
  have step (j : Fin 6) : Quot.mk BaseQuarterGlue (j,quarterApex) =
      Quot.mk BaseQuarterGlue (j+1,quarterApex) :=
    Quot.sound (BaseQuarterGlue.consecutive j quarterApex quarterApex rfl rfl rfl)
  have byNat (n : ℕ) :
      Quot.mk BaseQuarterGlue (Fin.ofNat 6 n,quarterApex) = baseFilledApex := by
    induction n with
    | zero => rfl
    | succ n prev =>
      have next : Fin.ofNat 6 (n+1) = (Fin.ofNat 6 n)+1 := by
        apply Fin.ext
        exact (Nat.mod_add_mod n 6 1).symm
      rw [next]
      exact (step _).symm.trans prev
  have eq : Fin.ofNat 6 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [eq] using byNat i.val

private theorem base_model_radius_zero_iff (q : Quot BaseQuarterGlue) :
    baseModelRadius q = 0 ↔ q = baseFilledApex := by
  constructor
  · intro zero
    induction q using Quot.inductionOn with
    | _ q =>
      obtain ⟨i,w⟩ := q
      change w.val.val.1 + w.val.val.2 = 0 at zero
      have a := w.val.property.1
      have b := w.val.property.2.1
      have same := (quarterApex_iff w).2 ⟨by linarith,by linarith⟩
      subst w
      exact base_model_apex_identifies i
  · rintro rfl
    change (0 : ℝ) + 0 = 0
    exact zero_add 0

private theorem actual_projection_commutes_filled_caps (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (x : Quot LiftedQuarterGlue) :
    baseOctantProjection (quarter_link_cap_homeomorphism axis sign w x).val =
      (base_quarter_cap_homeomorphism w.1 (capModelToBase x)).val := by
  induction x using Quot.inductionOn with
  | _ x =>
    exact actual_projection_on_branch_quarter axis sign w x.1 x.2

private theorem base_model_radius_nonnegative (q : Quot BaseQuarterGlue) :
    0 ≤ baseModelRadius q := by
  induction q using Quot.inductionOn with
  | _ q => exact add_nonneg q.2.val.property.1 q.2.val.property.2.1

private theorem base_model_radial_basis :
    (𝓝 baseFilledApex).HasBasis (fun ε : ℝ => 0 < ε)
      (fun ε => {q | baseModelRadius q < ε}) := by
  apply hasBasis_iff.2
  intro U
  constructor
  · intro top
    have inSector (i : Fin 6) :
        ∃ δ : ℝ, 0 < δ ∧ Metric.ball quarterApex δ ⊆
          (fun q : HalfQuarterDisk => Quot.mk BaseQuarterGlue (i,q)) ⁻¹' U := by
      let inclusion (q : HalfQuarterDisk) := Quot.mk BaseQuarterGlue (i,q)
      have constant : Continuous (fun _ : HalfQuarterDisk => i) := continuous_const
      have cont : Continuous inclusion := continuous_quot_mk.comp (constant.prodMk continuous_id)
      have root : inclusion quarterApex = baseFilledApex := base_model_apex_identifies i
      have preimage : inclusion ⁻¹' U ∈ 𝓝 quarterApex :=
        cont.continuousAt.preimage_mem_nhds (by rw [root]; exact top)
      exact Metric.nhds_basis_ball.mem_iff.1 preimage
    choose δ positive contained using inSector
    let ε := Finset.univ.inf' Finset.univ_nonempty δ
    have εpos : 0 < ε := (Finset.lt_inf'_iff _).2 fun i _ => positive i
    refine ⟨ε,εpos,?_⟩
    rintro q radius
    induction q using Quot.inductionOn with
    | _ q =>
      obtain ⟨i,x⟩ := q
      change x.val.val.1 + x.val.val.2 < ε at radius
      exact contained i (lt_of_le_of_lt (quarter_apex_dist_bound x)
        (radius.trans_le (Finset.inf'_le _ (Finset.mem_univ i))))
  · rintro ⟨ε,pos,contained⟩
    apply mem_of_superset (_ : {q | baseModelRadius q < ε} ∈ 𝓝 baseFilledApex) contained
    apply (isOpen_lt base_model_radius_continuous continuous_const).mem_nhds
    change baseModelRadius baseFilledApex < ε
    rw [(base_model_radius_zero_iff _).2 rfl]
    exact pos

private noncomputable def basePuncturedModelCoordinates :
    BaseModelWithoutApex ≃ₜ HalfOpenRadius × AddCircle (6 : ℝ) :=
  base_punctured_model_into_cap.symm.trans punctured_base_quarter_cylinder

private theorem base_punctured_coordinate_radius (q : BaseModelWithoutApex) :
    (basePuncturedModelCoordinates q).1.val.val = baseModelRadius q.val := by
  obtain ⟨x,rfl⟩ := base_punctured_model_into_cap.surjective q
  unfold basePuncturedModelCoordinates
  rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  induction x using Quot.inductionOn with | _ x => rfl

private noncomputable def basePuncturedSameRadius : BaseModelWithoutApex ≃ₜ PuncturedDiamond :=
  (basePuncturedModelCoordinates.trans (Homeomorph.prodCongr (Homeomorph.refl _)
    (AddCircle.homeomorphAddCircle (6 : ℝ) 4 (by norm_num) (by norm_num)))).trans
    target_punctured_diamond_coordinates.symm

private theorem base_punctured_same_radius (q : BaseModelWithoutApex) :
    diamondRadius (basePuncturedSameRadius q).val.val = baseModelRadius q.val := by
  let k := (basePuncturedModelCoordinates.trans (Homeomorph.prodCongr (Homeomorph.refl _)
    (AddCircle.homeomorphAddCircle (6 : ℝ) 4 (by norm_num) (by norm_num)))) q
  have check := congrArg (fun p : HalfOpenRadius × AddCircle (4 : ℝ) => p.1.val.val)
    (target_punctured_diamond_coordinates.apply_symm_apply k)
  exact check.trans (base_punctured_coordinate_radius q)

/-- A base neighborhood becomes an actual open disk when its common apex
is filled. The six sectors make one complete turn in this disk. -/
private noncomputable def base_filled_disk : Quot BaseQuarterGlue ≃ₜ SignedHalfDiamond := by
  let r := baseModelRadius
  let s : SignedHalfDiamond → ℝ := fun z => diamondRadius z.val
  let f := basePuncturedSameRadius
  have r0 : r baseFilledApex = 0 := (base_model_radius_zero_iff _).2 rfl
  have s0 : s diamondApex = 0 := (diamond_radius_zero_iff _).2 rfl
  have round (y : PuncturedDiamond) : r (f.symm y).val = s y.val := by
    have h := base_punctured_same_radius (f.symm y)
    change s (f (f.symm y)).val = r (f.symm y).val at h
    rw [f.apply_symm_apply] at h
    exact h.symm
  refine
    { toFun := fillRadiusMap r s diamondApex f
      invFun := fillRadiusMap s r baseFilledApex f.symm
      left_inv := fill_radius_inverse r s baseFilledApex diamondApex f.toEquiv
        base_model_radius_nonnegative base_model_radius_zero_iff s0
      right_inv := fill_radius_inverse s r diamondApex baseFilledApex f.symm.toEquiv
        diamond_radius_nonnegative diamond_radius_zero_iff r0
      continuous_toFun := continuous_fill_radius_map r s baseFilledApex diamondApex f
        f.continuous base_model_radius_nonnegative base_model_radius_zero_iff s0
        base_model_radius_continuous base_punctured_same_radius base_model_radial_basis diamond_radial_basis
      continuous_invFun := continuous_fill_radius_map s r diamondApex baseFilledApex f.symm
        f.symm.continuous diamond_radius_nonnegative diamond_radius_zero_iff r0
        (continuous_diamond_radius.comp continuous_subtype_val) round
        diamond_radial_basis base_model_radial_basis }

noncomputable def radialConeTwo (z : SignedHalfDiamond) : SignedHalfDiamond :=
  if positive : 0 < diamondRadius z.val then
    let coord := target_punctured_diamond_coordinates ⟨z,positive⟩
    (target_punctured_diamond_coordinates.symm (coord.1,2 • coord.2)).val
  else diamondApex

private theorem half_period_angle (x : AddCircle (12 : ℝ)) :
    AddCircle.homeomorphAddCircle (6 : ℝ) 4 (by norm_num) (by norm_num) (wrapLink 6 x) =
    2 • AddCircle.homeomorphAddCircle (12 : ℝ) 4 (by norm_num) (by norm_num) x := by
  let _ : Fact (0 < (12 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨r,hr,eq⟩ := AddCircle.eq_coe_Ico x
  rw [← eq,wrap_link_coe 6 r hr,AddCircle.homeomorphAddCircle_apply_mk,
    AddCircle.homeomorphAddCircle_apply_mk,← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  ring

private theorem base_model_wraps (q : quarterWithoutApex) :
    let atBase : BaseModelWithoutApex := ⟨capModelToBase q.val,by
      change 0 < baseModelRadius (capModelToBase q.val)
      rw [model_to_base_preserves_radius]
      exact q.property⟩
    basePuncturedModelCoordinates atBase =
      ((modelPuncturedCoordinates q).1,wrapLink 6 (modelPuncturedCoordinates q).2) := by
  obtain ⟨z,rfl⟩ := punctured_model_to_open_cap.surjective q
  induction z using Quot.inductionOn with
  | _ z =>
    obtain ⟨i,w⟩ := z
    dsimp only
    have same : (⟨capModelToBase (punctured_model_to_open_cap (Quot.mk puncturedQuarterGlue ⟨i,w⟩)).val,_⟩ :
        BaseModelWithoutApex) = base_punctured_model_into_cap (Quot.mk BasePuncturedGlue (linkSlotAt i,w)) :=
      Subtype.ext rfl
    rw [same]
    unfold basePuncturedModelCoordinates modelPuncturedCoordinates
    simp only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
    apply Prod.ext
    · rfl
    · exact base_sector_residue_angle i (punctured_half_quarter_sector w).2

private theorem filled_model_commutes (x : Quot LiftedQuarterGlue) :
    base_filled_disk (capModelToBase x) = radialConeTwo (filled_quarter_diamond x) := by
  by_cases positive : 0 < quarterModelRadius x
  · let q : quarterWithoutApex := ⟨x,positive⟩
    have positiveBase : 0 < baseModelRadius (capModelToBase x) := by
      rw [model_to_base_preserves_radius]
      exact positive
    let b : BaseModelWithoutApex := ⟨capModelToBase x,positiveBase⟩
    have source : filled_quarter_diamond x = (puncturedSameRadius q).val := by
      change fillRadiusMap _ _ diamondApex puncturedSameRadius x = _
      unfold fillRadiusMap
      rw [dite_eq_left positive]
      rfl
    have target : base_filled_disk (capModelToBase x) = (basePuncturedSameRadius b).val := by
      change fillRadiusMap _ _ diamondApex basePuncturedSameRadius (capModelToBase x) = _
      unfold fillRadiusMap
      rw [dite_eq_left positiveBase]
      rfl
    have valid : 0 < diamondRadius (filled_quarter_diamond x).val :=
      source ▸ (puncturedSameRadius q).property
    have eSource : (⟨filled_quarter_diamond x,valid⟩ : PuncturedDiamond) = puncturedSameRadius q :=
      Subtype.ext source
    unfold radialConeTwo
    rw [target,dite_eq_left valid,eSource]
    let sourceMap := AddCircle.homeomorphAddCircle (12 : ℝ) 4 (by norm_num) (by norm_num)
    let targetMap := AddCircle.homeomorphAddCircle (6 : ℝ) 4 (by norm_num) (by norm_num)
    let a := modelPuncturedCoordinates q
    let c := basePuncturedModelCoordinates b
    have src := target_punctured_diamond_coordinates.apply_symm_apply (a.1,sourceMap a.2)
    have dst := target_punctured_diamond_coordinates.apply_symm_apply (c.1,targetMap c.2)
    change target_punctured_diamond_coordinates (puncturedSameRadius q) = _ at src
    change target_punctured_diamond_coordinates (basePuncturedSameRadius b) = _ at dst
    rw [src]
    dsimp only
    have coordinates : c = (a.1,wrapLink 6 a.2) := base_model_wraps q
    have matching : (c.1,targetMap c.2) = (a.1,2 • sourceMap a.2) := by
      rw [coordinates]
      exact Prod.ext rfl (half_period_angle a.2)
    rw [← matching,← dst,Homeomorph.symm_apply_apply]
  · have baseNonpositive : ¬ 0 < baseModelRadius (capModelToBase x) := by
      rw [model_to_base_preserves_radius]
      exact positive
    have source : filled_quarter_diamond x = diamondApex := by
      change fillRadiusMap _ _ diamondApex puncturedSameRadius x = _
      unfold fillRadiusMap
      rw [dite_eq_right positive]
    have target : base_filled_disk (capModelToBase x) = diamondApex := by
      change fillRadiusMap _ _ diamondApex basePuncturedSameRadius (capModelToBase x) = _
      unfold fillRadiusMap
      rw [dite_eq_right baseNonpositive]
    have center : ¬ 0 < diamondRadius diamondApex.val := by
      change ¬ 0 < |(0 : ℝ)| + |(0 : ℝ)|
      norm_num
    rw [source,target]
    unfold radialConeTwo
    rw [dite_eq_right center]

/-- In genuine open disk charts the completed projection over a bottle
corner is the degree-two radial cone map, including the filled apex. -/
theorem actual_filled_base_projection_is_degree_two (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) :
    IsOpen (capComponent axis sign (axisRepresentativePoint axis sign w).val) ∧ IsOpen (baseCap w.1) ∧
    ∃ (source : capComponent axis sign (axisRepresentativePoint axis sign w).val ≃ₜ SignedHalfDiamond)
      (target : baseCap w.1 ≃ₜ SignedHalfDiamond),
      ∀ x, ∃ inside : baseOctantProjection x.val ∈ baseCap w.1,
        target ⟨baseOctantProjection x.val,inside⟩ = radialConeTwo (source x) := by
  let lift := quarter_link_cap_homeomorphism axis sign w
  let base := base_quarter_cap_homeomorphism w.1
  refine ⟨open_capComponent axis sign _,base_cap_open w.1,
    lift.symm.trans filled_quarter_diamond,base.symm.trans base_filled_disk,?_⟩
  intro x
  let q := lift.symm x
  have commutes := actual_projection_commutes_filled_caps axis sign w q
  change baseOctantProjection (lift (lift.symm x)).val = (base (capModelToBase q)).val at commutes
  rw [lift.apply_symm_apply] at commutes
  have inside : baseOctantProjection x.val ∈ baseCap w.1 := commutes.symm ▸ (base (capModelToBase q)).property
  refine ⟨inside,?_⟩
  have same : (⟨baseOctantProjection x.val,inside⟩ : baseCap w.1) = base (capModelToBase q) :=
    Subtype.ext commutes
  change base_filled_disk (base.symm ⟨baseOctantProjection x.val,inside⟩) =
    radialConeTwo (filled_quarter_diamond q)
  rw [same,base.symm_apply_apply]
  exact filled_model_commutes q

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
