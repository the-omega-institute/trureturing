/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBranchDisk
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The lifted and target disk models exhibit exact degree-three development at the apex. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletedSurface
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalSourceCap
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalTargetCap
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalVertexCaps

/-! The lifted and target disk models exhibit exact degree-three development at the apex. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set
open Set Filter
open scoped Topology

private abbrev CanonicalLiftedSector := Σ _ : Fin 12, CanonicalQuarterPoint

private noncomputable def canonicalLiftToActual (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (p : CanonicalLiftedSector) :
    LiftedPuncturedCap axis sign w := by
  refine ⟨mapLiftedQuarter axis sign w p.1 p.2.val,?_⟩
  rw [actual_quarter_preserves_radius]
  exact add_pos_of_pos_of_nonneg p.2.property p.2.val.val.property.2.1

/-- In a punctured lifted cap one may use exactly one of the two incident
sectors along an arc by keeping the incoming arc of each sector. -/
private theorem canonical_lift_to_actual_bijective (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) : Function.Bijective (canonicalLiftToActual axis sign w) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ same
    have equal := congrArg Subtype.val same
    change mapLiftedQuarter axis sign w i x.val = mapLiftedQuarter axis sign w j y.val at equal
    by_cases v : x.val.val.val.2 = 0
    · let prior : Fin 12 := i + 11
      have next : prior + 1 = i := cap_prev_succ i
      have adjacent := chosenQuarter_successor_glues axis sign w prior (swapQuarter x.val) v
      rw [next,swapQuarter_involutive x.val] at adjacent
      have classified := outgoing_quarter_classes axis sign w prior j (swapQuarter x.val) y.val
        v x.property (equal.symm.trans adjacent.symm)
      rcases classified with ⟨_,wrong⟩ | ⟨idx,pointEq⟩
      · have zero : y.val.val.val.1 = 0 := by
          rw [wrong]
          exact v
        exact (y.property.ne' zero).elim
      · rw [next] at idx
        rw [swapQuarter_involutive x.val] at pointEq
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext pointEq.symm)
    · have positive := lt_of_le_of_ne x.val.val.property.2.1 (fun eq => v eq.symm)
      obtain ⟨idx,pointEq⟩ := lifted_quarter_interior_identifies_sector axis sign w i j x.val y.val
        ⟨x.property,positive⟩ equal
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext pointEq)
  · rintro ⟨point,positive⟩
    obtain ⟨⟨i,q⟩,selected⟩ := lifted_quarters_cover_cap axis sign w point
    change mapLiftedQuarter axis sign w i q = point at selected
    rw [← selected,actual_quarter_preserves_radius] at positive
    by_cases inside : 0 < q.val.val.1
    · exact ⟨⟨i,⟨q,inside⟩⟩,Subtype.ext selected⟩
    · have u : q.val.val.1 = 0 := le_antisymm (le_of_not_gt inside) q.val.property.1
      have v : 0 < q.val.val.2 := by rwa [u,zero_add] at positive
      have same := chosenQuarter_successor_glues axis sign w i q u
      exact ⟨⟨i+1,⟨swapQuarter q,v⟩⟩,Subtype.ext (same.symm.trans selected)⟩

def capDevelopment (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign)
    (point : capComponent axis sign (axisRepresentativePoint axis sign w).val) : sphereAxisCap axis sign := by
  refine ⟨completedDevelopment point.val,?_⟩
  obtain ⟨x,inside⟩ := point
  induction x using Quot.inductionOn with
  | h x =>
    exact (cap_chart_has_center axis sign w x inside).1

private theorem cap_development_commutes_normalized_rotation (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (p : CanonicalLiftedSector) :
    (normalized_target_cap axis sign w (capDevelopment axis sign w (canonicalLiftToActual axis sign w p).val)).val =
      targetRotation (sphereSector p.1) p.2.val.val.val := by
  rw [normalized_target_cap_coordinates]
  exact actual_cap_quarter_rotation axis sign w p.1 p.2.val

private theorem target_normalized_radius (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (target : sphereAxisCap axis sign) :
    let uv := (normalized_target_cap axis sign w target).val
    |uv.1| + |uv.2| = transverseRadius axis target.val := by
  have coords := normalized_target_cap_coordinates axis sign w target
  dsimp only
  rw [coords]
  simp only [coordinatesInRayBasis, abs_mul, abs_signValue, one_mul]
  exact (radius_in_ordered_coordinates axis (targetAxisBasis axis sign w)
    (targetAxisBasis_at_center axis sign w) target.val).symm

private noncomputable def normalized_sector_fiber_equiv (z : SignedHalfDiamond) (nonzero : z.val ≠ (0,0)) :
    {x : CanonicalLiftedSector // targetRotation (sphereSector x.1) x.2.val.val.val = z.val} ≃ Fin 3 := by
  let q := Classical.choose (canonical_quarter_preimage z nonzero)
  have matchQ := (Classical.choose_spec (canonical_quarter_preimage z nonzero)).1
  have unique := (Classical.choose_spec (canonical_quarter_preimage z nonzero)).2
  let select := {i : Fin 12 // sphereSector i = q.1}
  let fiber := {x : CanonicalLiftedSector // targetRotation (sphereSector x.1) x.2.val.val.val = z.val}
  have matched (x : fiber) : (⟨sphereSector x.val.1, x.val.2⟩ : Σ _ : Fin 4, CanonicalQuarterPoint) = q :=
    unique _ x.property
  let e : fiber ≃ select :=
    { toFun := fun x => ⟨x.val.1, congrArg Sigma.fst (matched x)⟩
      invFun := fun i => ⟨⟨i.val,q.2⟩,by rw [i.property]; exact matchQ⟩
      left_inv := by
        intro x
        apply Subtype.ext
        have ht := congrArg (fun y : (Σ _ : Fin 4, CanonicalQuarterPoint) => y.2) (matched x)
        exact congrArg (Sigma.mk x.val.1) ht.symm
      right_inv := fun _ => rfl }
  exact e.trans ((Fintype.equivFin select).trans (finCongr (link_interval_degrees.2 q.1)))

/-- Within each actual lifted axis neighborhood a punctured target has
three distinct preimages. Both open sectors and sector seams are included. -/
private theorem actual_lifted_cap_local_degree_three (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (target : sphereAxisCap axis sign)
    (punctured : 0 < transverseRadius axis target.val) :
    Nonempty ({x : LiftedPuncturedCap axis sign w // capDevelopment axis sign w x.val = target} ≃ Fin 3) := by
  let h := normalized_target_cap axis sign w
  let z := h target
  have nonzero : z.val ≠ (0,0) := by
    intro zero
    have radius := target_normalized_radius axis sign w target
    change |z.val.1| + |z.val.2| = transverseRadius axis target.val at radius
    rw [zero] at radius
    simp at radius
    linarith
  let c := Equiv.ofBijective (canonicalLiftToActual axis sign w) (canonical_lift_to_actual_bijective axis sign w)
  have agrees (p : CanonicalLiftedSector) :
      targetRotation (sphereSector p.1) p.2.val.val.val = z.val ↔
        capDevelopment axis sign w (c p).val = target := by
    change targetRotation (sphereSector p.1) p.2.val.val.val = z.val ↔
      capDevelopment axis sign w (canonicalLiftToActual axis sign w p).val = target
    rw [← cap_development_commutes_normalized_rotation axis sign w p]
    constructor
    · intro same
      exact h.injective (Subtype.ext same)
    · intro same
      exact congrArg (fun s : sphereAxisCap axis sign => (h s).val) same
  exact ⟨(c.subtypeEquiv agrees).symm.trans (normalized_sector_fiber_equiv z nonzero)⟩

private noncomputable def developedPuncturedDiamond (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign)
    (point : LiftedPuncturedCap axis sign w) : PuncturedDiamond := by
  let target := capDevelopment axis sign w point.val
  refine ⟨normalized_target_cap axis sign w target,?_⟩
  change |(normalized_target_cap axis sign w target).val.1| +
    |(normalized_target_cap axis sign w target).val.2| > 0
  rw [target_normalized_radius axis sign w target]
  exact point.property

private noncomputable def actualLiftOfQuarter (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : PuncturedHalfQuarter) :
    LiftedPuncturedCap axis sign w :=
  ⟨quarter_link_cap_homeomorphism axis sign w (Quot.mk LiftedQuarterGlue ⟨i,q.val⟩),by
    rw [coordinate_radius_agrees]
    exact q.property⟩

theorem quarter_representatives_cover_punctured_lift (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (x : LiftedPuncturedCap axis sign w) :
    ∃ (i : Fin 12) (q : PuncturedHalfQuarter), actualLiftOfQuarter axis sign w i q = x := by
  let h := quarter_link_cap_homeomorphism axis sign w
  let z := h.symm x.val
  have eq : h z = x.val := h.apply_symm_apply _
  have rad := coordinate_radius_agrees axis sign w z
  change transverseRadius axis (completedDevelopment (h z).val) = _ at rad
  rw [eq] at rad
  have positive := x.property
  rw [rad] at positive
  have rep : ∃ i q, Quot.mk LiftedQuarterGlue ⟨i,q⟩ = z := by
    induction z using Quot.inductionOn with | _ a => exact ⟨a.1,a.2,rfl⟩
  obtain ⟨i,q,eqRep⟩ := rep
  rw [← eqRep] at positive
  exact ⟨i,⟨q,positive⟩,Subtype.ext ((congrArg h eqRep).trans eq)⟩

private theorem lift_coordinates_on_actual_quarter (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : PuncturedHalfQuarter) :
    punctured_lifted_cap_coordinates axis sign w (actualLiftOfQuarter axis sign w i q) =
      ((punctured_half_quarter_sector q).1,
        (↑((i.val : ℝ)+(punctured_half_quarter_sector q).2.val) : AddCircle (12 : ℝ))) := by
  let small := Quot.mk puncturedQuarterGlue ⟨i,q⟩
  have image : punctured_lifted_cap_coordinates axis sign w (actualLiftOfQuarter axis sign w i q) =
      punctured_quarters_half_cylinder small := by
    unfold punctured_lifted_cap_coordinates
    dsimp only [Homeomorph.trans_apply]
    congr 1
    apply punctured_model_to_open_cap.injective
    rw [Homeomorph.apply_symm_apply]
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    rfl
  rw [image]
  rfl

private theorem reduce_sphere_sector_angle (i : Fin 12) (t : LinkInterval) :
    (↑(((sphereSector i).val : ℝ)+t.val) : AddCircle (4 : ℝ)) =
      wrapLink 4 (↑((i.val : ℝ)+t.val) : AddCircle (12 : ℝ)) := by
  have pointwise := exact_link_map_commutes (degree := 3) (by decide : 0 < 4) (by decide)
    (Quot.mk (JoinLinkEnds 12) ⟨i,t⟩)
  change (↑(((sphereSector i).val : ℝ)+t.val) : AddCircle ((4 : ℕ) : ℝ)) =
    wrapLink ((4 : ℕ) : ℝ) (↑((i.val : ℝ)+t.val) : AddCircle ((12 : ℕ) : ℝ)) at pointwise
  simpa only [Nat.cast_ofNat] using pointwise

private theorem recovered_quarter_values (q : PuncturedHalfQuarter) :
    let r := (punctured_half_quarter_sector q).1.val.val
    let t := (punctured_half_quarter_sector q).2.val
    q.val.val.val = (r*(1-t),r*t) := by
  dsimp only
  let u := q.val.val.val.1
  let v := q.val.val.val.2
  change (u,v) = ((u+v)*(1-v/(u+v)),(u+v)*(v/(u+v)))
  have ne : u + v ≠ 0 := q.property.ne'
  apply Prod.ext <;> dsimp only <;> field_simp
  ring

/-- In the actual punctured source and target neighborhoods development preserves
radius and reduces the angular period from twelve to four. -/
private theorem actual_development_is_angular_wrapping (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (x : LiftedPuncturedCap axis sign w) :
    let coordinate := punctured_lifted_cap_coordinates axis sign w x
    target_punctured_diamond_coordinates (developedPuncturedDiamond axis sign w x) =
      (coordinate.1,wrapLink 4 coordinate.2) := by
  obtain ⟨i,q,rfl⟩ := quarter_representatives_cover_punctured_lift axis sign w x
  dsimp only
  rw [lift_coordinates_on_actual_quarter,← reduce_sphere_sector_angle]
  apply target_punctured_diamond_coordinates.symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  apply Subtype.ext
  rw [target_punctured_diamond_angular_representative]
  change (normalized_target_cap axis sign w
    (capDevelopment axis sign w (actualLiftOfQuarter axis sign w i q).val)).val = _
  rw [normalized_target_cap_coordinates]
  change coordinatesInRayBasis _ _ (completedDevelopment (mapLiftedQuarter axis sign w i q.val).val).val = _
  rw [actual_cap_quarter_rotation,recovered_quarter_values]

private def filledQuarterApex : Quot LiftedQuarterGlue := Quot.mk _ ⟨0,quarterApex⟩

private theorem model_radius_nonnegative (q : Quot LiftedQuarterGlue) : 0 ≤ quarterModelRadius q := by
  induction q using Quot.inductionOn with
  | _ q =>
    exact add_nonneg q.2.val.property.1 q.2.val.property.2.1

private theorem model_radius_zero_iff (q : Quot LiftedQuarterGlue) :
    quarterModelRadius q = 0 ↔ q = filledQuarterApex := by
  constructor
  · intro zero
    induction q using Quot.inductionOn with
    | _ q =>
      obtain ⟨i,w⟩ := q
      change w.val.val.1 + w.val.val.2 = 0 at zero
      have a := w.val.property.1
      have b := w.val.property.2.1
      have apex := (quarterApex_iff w).2 ⟨by linarith,by linarith⟩
      subst w
      exact all_cap_apexes_identified i
  · rintro rfl
    change (0 : ℝ) + 0 = 0
    exact zero_add 0

theorem quarter_apex_dist_bound (q : HalfQuarterDisk) :
    dist q quarterApex ≤ q.val.val.1 + q.val.val.2 := by
  have a := q.val.property.1
  have b := q.val.property.2.1
  rw [Subtype.dist_eq,Subtype.dist_eq,Prod.dist_eq]
  change max (dist q.val.val.1 (0 : ℝ)) (dist q.val.val.2 (0 : ℝ)) ≤ _
  rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg a,abs_of_nonneg b]
  exact max_le (le_add_of_nonneg_right b) (le_add_of_nonneg_left a)

private theorem filled_quarter_radial_basis :
    (𝓝 filledQuarterApex).HasBasis (fun ε : ℝ => 0 < ε)
      (fun ε => {q | quarterModelRadius q < ε}) := by
  apply hasBasis_iff.2
  intro U
  constructor
  · intro top
    have oneSector (i : Fin 12) :
        ∃ δ : ℝ, 0 < δ ∧
          Metric.ball quarterApex δ ⊆ (fun q : HalfQuarterDisk => Quot.mk LiftedQuarterGlue ⟨i,q⟩) ⁻¹' U := by
      let inclusion (q : HalfQuarterDisk) := Quot.mk LiftedQuarterGlue ⟨i,q⟩
      have cont : Continuous inclusion := continuous_quot_mk.comp (continuous_sigmaMk (i := i))
      have root : inclusion quarterApex = filledQuarterApex := all_cap_apexes_identified i
      have preimage : inclusion ⁻¹' U ∈ 𝓝 quarterApex :=
        cont.continuousAt.preimage_mem_nhds (by rw [root]; exact top)
      exact Metric.nhds_basis_ball.mem_iff.1 preimage
    choose δ positive contained using oneSector
    let ε := Finset.univ.inf' Finset.univ_nonempty δ
    have εpos : 0 < ε := (Finset.lt_inf'_iff _).2 fun i _ => positive i
    have small (i : Fin 12) : ε ≤ δ i := Finset.inf'_le _ (Finset.mem_univ i)
    refine ⟨ε,εpos,?_⟩
    rintro q radius
    induction q using Quot.inductionOn with
    | _ q =>
      obtain ⟨i,w⟩ := q
      change w.val.val.1 + w.val.val.2 < ε at radius
      apply contained i
      exact lt_of_le_of_lt (quarter_apex_dist_bound _) (radius.trans_le (small i))
  · rintro ⟨ε,positive,small⟩
    apply mem_of_superset (_ : {q | quarterModelRadius q < ε} ∈ 𝓝 filledQuarterApex) small
    apply (isOpen_lt continuous_quarterModelRadius continuous_const).mem_nhds
    change quarterModelRadius filledQuarterApex < ε
    rw [(model_radius_zero_iff _).2 rfl]
    exact positive

def diamondApex : SignedHalfDiamond := ⟨(0,0),by norm_num⟩

theorem diamond_radius_nonnegative (z : SignedHalfDiamond) : 0 ≤ diamondRadius z.val :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem diamond_radius_zero_iff (z : SignedHalfDiamond) :
    diamondRadius z.val = 0 ↔ z = diamondApex := by
  constructor
  · intro zero
    apply Subtype.ext
    apply Prod.ext
    · apply abs_eq_zero.mp
      exact le_antisymm (by linarith [abs_nonneg z.val.2,show |z.val.1| + |z.val.2| = 0 from zero])
        (abs_nonneg _)
    · apply abs_eq_zero.mp
      exact le_antisymm (by linarith [abs_nonneg z.val.1,show |z.val.1| + |z.val.2| = 0 from zero])
        (abs_nonneg _)
  · rintro rfl
    norm_num [diamondRadius,diamondApex]

theorem diamond_radial_basis :
    (𝓝 diamondApex).HasBasis (fun ε : ℝ => 0 < ε)
      (fun ε => {z | diamondRadius z.val < ε}) := by
  apply hasBasis_iff.2
  intro U
  constructor
  · intro hU
    obtain ⟨ε,pos,contained⟩ := Metric.nhds_basis_ball.mem_iff.1 hU
    refine ⟨ε,pos,fun z hz => contained ?_⟩
    rw [Metric.mem_ball,Subtype.dist_eq,Prod.dist_eq]
    change max (dist z.val.1 (0 : ℝ)) (dist z.val.2 (0 : ℝ)) < ε
    rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff]
    change |z.val.1| + |z.val.2| < ε at hz
    exact ⟨by linarith [abs_nonneg z.val.2],by linarith [abs_nonneg z.val.1]⟩
  · rintro ⟨ε,pos,contained⟩
    apply mem_of_superset (_ : {z | diamondRadius z.val < ε} ∈ 𝓝 diamondApex) contained
    apply (isOpen_lt (continuous_diamond_radius.comp continuous_subtype_val) continuous_const).mem_nhds
    change diamondRadius diamondApex.val < ε
    rw [(diamond_radius_zero_iff _).2 rfl]
    exact pos

noncomputable def modelPuncturedCoordinates :
    quarterWithoutApex ≃ₜ HalfOpenRadius × AddCircle (12 : ℝ) :=
  punctured_model_to_open_cap.symm.trans punctured_quarters_half_cylinder

private theorem model_punctured_coordinate_radius (q : quarterWithoutApex) :
    (modelPuncturedCoordinates q).1.val.val = quarterModelRadius q.val := by
  obtain ⟨z,rfl⟩ := punctured_model_to_open_cap.surjective q
  unfold modelPuncturedCoordinates
  rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  induction z using Quot.inductionOn with
  | _ z => rfl

noncomputable def puncturedSameRadius : quarterWithoutApex ≃ₜ PuncturedDiamond :=
  (modelPuncturedCoordinates.trans (Homeomorph.prodCongr (Homeomorph.refl _)
    (AddCircle.homeomorphAddCircle (12 : ℝ) 4 (by norm_num) (by norm_num)))).trans
    target_punctured_diamond_coordinates.symm

private theorem punctured_same_radius (q : quarterWithoutApex) :
    diamondRadius (puncturedSameRadius q).val.val = quarterModelRadius q.val := by
  let k := (modelPuncturedCoordinates.trans (Homeomorph.prodCongr (Homeomorph.refl _)
    (AddCircle.homeomorphAddCircle (12 : ℝ) 4 (by norm_num) (by norm_num)))) q
  have check := congrArg (fun p : HalfOpenRadius × AddCircle (4 : ℝ) => p.1.val.val)
    (target_punctured_diamond_coordinates.apply_symm_apply k)
  exact check.trans (model_punctured_coordinate_radius q)

noncomputable def fillRadiusMap {X Y : Type*} (radiusX : X → ℝ) (radiusY : Y → ℝ)
    (centerY : Y) (f : {x : X // 0 < radiusX x} → {y : Y // 0 < radiusY y}) (x : X) : Y :=
  if positive : 0 < radiusX x then (f ⟨x,positive⟩).val else centerY

private theorem fill_radius_map_preserves {X Y : Type*} (radiusX : X → ℝ) (radiusY : Y → ℝ)
    (centerY : Y) (f : {x : X // 0 < radiusX x} → {y : Y // 0 < radiusY y})
    (hx : ∀ x, 0 ≤ radiusX x) (hy : radiusY centerY = 0)
    (hr : ∀ x, radiusY (f x).val = radiusX x.val) (x : X) :
    radiusY (fillRadiusMap radiusX radiusY centerY f x) = radiusX x := by
  unfold fillRadiusMap
  split
  · exact hr _
  · rename_i h
    rw [hy]
    exact (le_antisymm (le_of_not_gt h) (hx x)).symm

theorem continuous_fill_radius_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (radiusX : X → ℝ) (radiusY : Y → ℝ) (centerX : X) (centerY : Y)
    (f : {x : X // 0 < radiusX x} → {y : Y // 0 < radiusY y}) (hf : Continuous f)
    (nonnegative : ∀ x, 0 ≤ radiusX x) (center_unique : ∀ x, radiusX x = 0 ↔ x = centerX)
    (centerY_zero : radiusY centerY = 0)
    (cont_radius : Continuous radiusX) (hr : ∀ x, radiusY (f x).val = radiusX x.val)
    (bx : (𝓝 centerX).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => {x | radiusX x < ε}))
    (by' : (𝓝 centerY).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => {y | radiusY y < ε})) :
    Continuous (fillRadiusMap radiusX radiusY centerY f) := by
  let extended := fillRadiusMap radiusX radiusY centerY f
  have center : extended centerX = centerY := by
    unfold extended fillRadiusMap
    rw [dite_eq_right (by rw [(center_unique _).2 rfl]; exact lt_irrefl 0)]
  have preserved := fill_radius_map_preserves radiusX radiusY centerY f nonnegative centerY_zero hr
  have along : ContinuousOn extended {x | 0 < radiusX x} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have agree : ({x | 0 < radiusX x} : Set X).domRestrict extended = fun x => (f x).val := by
      funext x
      change extended x.val = (f x).val
      unfold extended fillRadiusMap
      have positive : 0 < radiusX x.val := x.property
      rw [dite_eq_left positive]
      exact congrArg (fun point => (f point).val) (Subtype.ext rfl)
    rw [agree]
    exact continuous_subtype_val.comp hf
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases positive : 0 < radiusX x
  · exact along.continuousAt ((isOpen_lt continuous_const cont_radius).mem_nhds positive)
  · have same : x = centerX := (center_unique _).1 (le_antisymm (le_of_not_gt positive) (nonnegative x))
    subst x
    change Tendsto extended (𝓝 centerX) (𝓝 (extended centerX))
    rw [center,bx.tendsto_iff by']
    intro ε hε
    refine ⟨ε,hε,fun x small => ?_⟩
    change radiusY (fillRadiusMap radiusX radiusY centerY f x) < ε
    rw [preserved]
    exact small

theorem fill_radius_inverse {X Y : Type*} (radiusX : X → ℝ) (radiusY : Y → ℝ)
    (centerX : X) (centerY : Y)
    (f : {x : X // 0 < radiusX x} ≃ {y : Y // 0 < radiusY y})
    (nonnegative : ∀ x, 0 ≤ radiusX x) (center_unique : ∀ x, radiusX x = 0 ↔ x = centerX)
    (centerY_zero : radiusY centerY = 0) :
    Function.LeftInverse (fillRadiusMap radiusY radiusX centerX f.symm)
      (fillRadiusMap radiusX radiusY centerY f) := by
  intro x
  by_cases positive : 0 < radiusX x
  · have atY : 0 < radiusY (f ⟨x,positive⟩).val := (f ⟨x,positive⟩).property
    unfold fillRadiusMap
    rw [dite_eq_left positive,dite_eq_left atY]
    exact congrArg Subtype.val (f.symm_apply_apply ⟨x,positive⟩)
  · have same : x = centerX := (center_unique _).1
      (le_antisymm (le_of_not_gt positive) (nonnegative x))
    unfold fillRadiusMap
    rw [dite_eq_right positive,dite_eq_right (by rw [centerY_zero]; exact lt_irrefl 0),same]

/-- Filling the shared apex gives an open disk with the same radius as
the lifted quarters and a single complete turn for each twelve-sector link. -/
noncomputable def filled_quarter_diamond : Quot LiftedQuarterGlue ≃ₜ SignedHalfDiamond := by
  let r := quarterModelRadius
  let s : SignedHalfDiamond → ℝ := fun z => diamondRadius z.val
  let f := puncturedSameRadius
  have r0 : r filledQuarterApex = 0 := (model_radius_zero_iff _).2 rfl
  have s0 : s diamondApex = 0 := (diamond_radius_zero_iff _).2 rfl
  have hround (y : PuncturedDiamond) : r (f.symm y).val = s y.val := by
    have hh := punctured_same_radius (f.symm y)
    change s (f (f.symm y)).val = r (f.symm y).val at hh
    rw [f.apply_symm_apply] at hh
    exact hh.symm
  refine
    { toFun := fillRadiusMap r s diamondApex f
      invFun := fillRadiusMap s r filledQuarterApex f.symm
      left_inv := fill_radius_inverse r s filledQuarterApex diamondApex f.toEquiv
        model_radius_nonnegative model_radius_zero_iff s0
      right_inv := fill_radius_inverse s r diamondApex filledQuarterApex f.symm.toEquiv
        diamond_radius_nonnegative diamond_radius_zero_iff r0
      continuous_toFun := continuous_fill_radius_map r s filledQuarterApex diamondApex f
        f.continuous model_radius_nonnegative model_radius_zero_iff s0
        continuous_quarterModelRadius punctured_same_radius filled_quarter_radial_basis diamond_radial_basis
      continuous_invFun := continuous_fill_radius_map s r diamondApex filledQuarterApex f.symm
        f.symm.continuous diamond_radius_nonnegative diamond_radius_zero_iff r0
        (continuous_diamond_radius.comp continuous_subtype_val) hround
        diamond_radial_basis filled_quarter_radial_basis }

noncomputable def radialConeThree (z : SignedHalfDiamond) : SignedHalfDiamond :=
  if positive : 0 < diamondRadius z.val then
    let rθ := target_punctured_diamond_coordinates ⟨z,positive⟩
    (target_punctured_diamond_coordinates.symm (rθ.1,3 • rθ.2)).val
  else diamondApex

private noncomputable def liftedDiskCoordinates (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) :
    capComponent axis sign (axisRepresentativePoint axis sign w).val ≃ₜ SignedHalfDiamond :=
  (quarter_link_cap_homeomorphism axis sign w).symm.trans filled_quarter_diamond

private theorem wrap_link_four_is_triple (x : AddCircle (12 : ℝ)) :
    wrapLink 4 x = 3 • AddCircle.homeomorphAddCircle (12 : ℝ) 4 (by norm_num) (by norm_num) x := by
  let _ : Fact (0 < (12 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨r,hr,atR⟩ := AddCircle.eq_coe_Ico x
  rw [← atR,wrap_link_coe 4 r hr,AddCircle.homeomorphAddCircle_apply_mk,← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  ring

private theorem actual_coords_match_model (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign)
    (x : LiftedPuncturedCap axis sign w) :
    let model := (quarter_link_cap_homeomorphism axis sign w).symm x.val
    let positive : 0 < quarterModelRadius model := by
      rw [← coordinate_radius_agrees axis sign w model,Homeomorph.apply_symm_apply]
      exact x.property
    modelPuncturedCoordinates ⟨model,positive⟩ = punctured_lifted_cap_coordinates axis sign w x := by
  obtain ⟨i,q,rfl⟩ := quarter_representatives_cover_punctured_lift axis sign w x
  dsimp only
  rw [lift_coordinates_on_actual_quarter]
  have positive : 0 < quarterModelRadius ((quarter_link_cap_homeomorphism axis sign w).symm
      (actualLiftOfQuarter axis sign w i q).val) := by
    rw [← coordinate_radius_agrees,Homeomorph.apply_symm_apply]
    exact (actualLiftOfQuarter axis sign w i q).property
  have rep :
      (⟨(quarter_link_cap_homeomorphism axis sign w).symm
        (actualLiftOfQuarter axis sign w i q).val,positive⟩ : quarterWithoutApex) =
      punctured_model_to_open_cap (Quot.mk _ ⟨i,q⟩) := by
    apply Subtype.ext
    change (quarter_link_cap_homeomorphism axis sign w).symm
      (quarter_link_cap_homeomorphism axis sign w (Quot.mk LiftedQuarterGlue ⟨i,q.val⟩)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [rep]
  unfold modelPuncturedCoordinates
  rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

/-- Filling the branch point gives two genuine disk charts. In these charts
development is the degree-three radial cone map, including its apex. -/
theorem actual_filled_development_is_degree_three (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) :
    IsOpen (capComponent axis sign (axisRepresentativePoint axis sign w).val) ∧
    IsOpen (sphereAxisCap axis sign) ∧
    ∃ (source : capComponent axis sign (axisRepresentativePoint axis sign w).val ≃ₜ SignedHalfDiamond)
      (target : sphereAxisCap axis sign ≃ₜ SignedHalfDiamond),
      ∀ x, target (capDevelopment axis sign w x) = radialConeThree (source x) := by
  refine ⟨open_capComponent axis sign _,open_sphereAxisCap axis sign,
    liftedDiskCoordinates axis sign w,normalized_target_cap axis sign w,?_⟩
  intro x
  let h := quarter_link_cap_homeomorphism axis sign w
  let y := h.symm x
  have radius_eq : transverseRadius axis (completedDevelopment x.val) = quarterModelRadius y := by
    rw [← coordinate_radius_agrees axis sign w y]
    change _ = transverseRadius axis (completedDevelopment (h (h.symm x)).val)
    rw [h.apply_symm_apply]
  change normalized_target_cap axis sign w (capDevelopment axis sign w x) =
    radialConeThree (filled_quarter_diamond y)
  by_cases positive : 0 < quarterModelRadius y
  · let q : quarterWithoutApex := ⟨y,positive⟩
    let p : LiftedPuncturedCap axis sign w := ⟨x,radius_eq.symm ▸ positive⟩
    have coords := actual_coords_match_model axis sign w p
    have source : filled_quarter_diamond y = (puncturedSameRadius q).val := by
      change fillRadiusMap _ _ diamondApex puncturedSameRadius y = _
      unfold fillRadiusMap
      rw [dite_eq_left positive]
      rfl
    have valid : 0 < diamondRadius (filled_quarter_diamond y).val := source ▸ (puncturedSameRadius q).property
    have exactTarget := actual_development_is_angular_wrapping axis sign w p
    change target_punctured_diamond_coordinates (developedPuncturedDiamond axis sign w p) =
      ((punctured_lifted_cap_coordinates axis sign w p).1,
        wrapLink 4 (punctured_lifted_cap_coordinates axis sign w p).2) at exactTarget
    have exactSource := target_punctured_diamond_coordinates.apply_symm_apply
      ((Homeomorph.prodCongr (Homeomorph.refl HalfOpenRadius)
        (AddCircle.homeomorphAddCircle (12 : ℝ) 4 (by norm_num) (by norm_num))) (modelPuncturedCoordinates q))
    change target_punctured_diamond_coordinates (puncturedSameRadius q) =
      ((modelPuncturedCoordinates q).1,
        AddCircle.homeomorphAddCircle (12 : ℝ) 4 (by norm_num) (by norm_num) (modelPuncturedCoordinates q).2)
      at exactSource
    unfold radialConeThree
    rw [dite_eq_left valid]
    have eqSource : (⟨filled_quarter_diamond y,valid⟩ : PuncturedDiamond) = puncturedSameRadius q :=
      Subtype.ext source
    rw [eqSource,exactSource]
    have sameModel : modelPuncturedCoordinates q = punctured_lifted_cap_coordinates axis sign w p := coords
    rw [sameModel]
    dsimp only
    rw [← wrap_link_four_is_triple,← exactTarget,Homeomorph.symm_apply_apply]
    rfl
  · have source : filled_quarter_diamond y = diamondApex := by
      change fillRadiusMap _ _ diamondApex puncturedSameRadius y = _
      unfold fillRadiusMap
      rw [dite_eq_right positive]
    rw [source]
    have zeroApex := (diamond_radius_zero_iff diamondApex).2 rfl
    unfold radialConeThree
    rw [dite_eq_right (by rw [zeroApex]; exact lt_irrefl 0)]
    apply (diamond_radius_zero_iff _).1
    change |(normalized_target_cap axis sign w (capDevelopment axis sign w x)).val.1| +
      |(normalized_target_cap axis sign w (capDevelopment axis sign w x)).val.2| = 0
    rw [target_normalized_radius axis sign w (capDevelopment axis sign w x)]
    change transverseRadius axis (completedDevelopment x.val) = 0
    rw [radius_eq]
    exact le_antisymm (le_of_not_gt positive) (by
      have nonneg := diamond_radius_nonnegative
        (normalized_target_cap axis sign w (capDevelopment axis sign w x))
      change 0 ≤ |(normalized_target_cap axis sign w (capDevelopment axis sign w x)).val.1| +
        |(normalized_target_cap axis sign w (capDevelopment axis sign w x)).val.2| at nonneg
      rw [target_normalized_radius axis sign w (capDevelopment axis sign w x)] at nonneg
      exact radius_eq ▸ nonneg)

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
