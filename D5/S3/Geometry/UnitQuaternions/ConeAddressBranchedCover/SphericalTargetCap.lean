/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalTargetCap
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The target sphere cap is a diamond with a four-sector angular coordinate. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletedSurface
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalVertexCaps

/-! The target sphere cap is a diamond with a four-sector angular coordinate. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
open Set

abbrev SignedHalfDiamond := {uv : ℝ × ℝ // |uv.1| + |uv.2| < (1/2 : ℝ)}

theorem radius_in_ordered_coordinates (axis : Corner) (p : Equiv.Perm Corner)
    (center : p 0 = axis) (s : UnitSphere) :
    transverseRadius axis s = |s.val (p 1)| + |s.val (p 2)| := by
  unfold transverseRadius
  rw [← Equiv.sum_comp p]
  have address (i : Corner) : p i = axis ↔ i = 0 := by rw [← center,p.apply_eq_iff_eq]
  simp only [address, Fin.sum_univ_three]
  norm_num

private theorem diamond_squares_lt_one (uv : SignedHalfDiamond) :
    uv.val.1^2 + uv.val.2^2 < 1 := by
  have positive : 0 ≤ |uv.val.1| + |uv.val.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have bound := pow_lt_pow_left₀ uv.property positive (by decide : 2 ≠ 0)
  nlinarith [mul_nonneg (abs_nonneg uv.val.1) (abs_nonneg uv.val.2),
    sq_abs uv.val.1, sq_abs uv.val.2]

private noncomputable def diamondOrderedVector (sign : Bool) (uv : SignedHalfDiamond) : Corner → ℝ :=
  ![signValue sign * Real.sqrt (1-uv.val.1^2-uv.val.2^2),uv.val.1,uv.val.2]

private noncomputable def diamondSpherePoint (p : Equiv.Perm Corner) (sign : Bool)
    (uv : SignedHalfDiamond) : UnitSphere := by
  refine ⟨fun k => diamondOrderedVector sign uv (p.symm k),?_⟩
  have nonnegative : 0 ≤ 1-uv.val.1^2-uv.val.2^2 := by linarith [diamond_squares_lt_one uv]
  unfold isUnit
  rw [← Equiv.sum_comp p]
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_three]
  change (signValue sign * Real.sqrt (1-uv.val.1^2-uv.val.2^2))^2 + uv.val.1^2 + uv.val.2^2 = 1
  rw [mul_pow,signValue_sq,one_mul,Real.sq_sqrt nonnegative]
  ring

private theorem diamondSpherePoint_coordinates (p : Equiv.Perm Corner) (sign : Bool)
    (uv : SignedHalfDiamond) (i : Corner) :
    (diamondSpherePoint p sign uv).val (p i) = diamondOrderedVector sign uv i := by
  change diamondOrderedVector sign uv (p.symm (p i)) = _
  rw [Equiv.symm_apply_apply]

private theorem diamondSpherePoint_in_cap (axis : Corner) (p : Equiv.Perm Corner)
    (center : p 0 = axis) (sign : Bool) (uv : SignedHalfDiamond) :
    diamondSpherePoint p sign uv ∈ sphereAxisCap axis sign := by
  change 0 < signValue sign * (diamondSpherePoint p sign uv).val axis ∧
    transverseRadius axis (diamondSpherePoint p sign uv) < 1/2
  constructor
  · rw [← center, diamondSpherePoint_coordinates]
    change 0 < signValue sign * (signValue sign * Real.sqrt (1-uv.val.1^2-uv.val.2^2))
    rw [← mul_assoc,← pow_two,signValue_sq,one_mul]
    exact Real.sqrt_pos.2 (by linarith [diamond_squares_lt_one uv])
  · rw [radius_in_ordered_coordinates axis p center,diamondSpherePoint_coordinates,diamondSpherePoint_coordinates]
    exact uv.property

private theorem diamondSpherePoint_continuous (p : Equiv.Perm Corner) (sign : Bool) :
    Continuous (diamondSpherePoint p sign) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  have coords : Continuous (fun uv : SignedHalfDiamond => uv.val) := continuous_subtype_val
  have first := continuous_fst.comp coords
  have second := continuous_snd.comp coords
  have ordered (i : Corner) : Continuous (fun uv : SignedHalfDiamond => diamondOrderedVector sign uv i) := by
    fin_cases i
    · change Continuous (fun uv : SignedHalfDiamond => signValue sign * Real.sqrt (1-uv.val.1^2-uv.val.2^2))
      exact continuous_const.mul
        (Real.continuous_sqrt.comp ((continuous_const.sub (first.pow 2)).sub (second.pow 2)))
    · exact first
    · exact second
  exact ordered (p.symm k)

/-- The actual signed sphere cap is the open diamond of its two transverse
coordinates. The fixed central sign selects the square root. -/
private noncomputable def signed_cap_diamond (axis : Corner) (p : Equiv.Perm Corner) (center : p 0 = axis)
    (sign : Bool) : sphereAxisCap axis sign ≃ₜ SignedHalfDiamond where
  toFun q := ⟨(q.val.val (p 1), q.val.val (p 2)), by
    rw [← radius_in_ordered_coordinates axis p center]
    exact q.property.2⟩
  invFun uv := ⟨diamondSpherePoint p sign uv,diamondSpherePoint_in_cap axis p center sign uv⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    obtain ⟨i,rfl⟩ := p.surjective k
    rw [diamondSpherePoint_coordinates]
    have unit := (Equiv.sum_comp p (fun j => q.val.val j ^ 2)).trans q.val.property
    rw [Fin.sum_univ_three] at unit
    have squared : 1-q.val.val (p 1)^2-q.val.val (p 2)^2 = q.val.val (p 0)^2 := by linarith
    have signed : 0 < signValue sign * q.val.val (p 0) := by
      rw [center]
      exact q.property.1
    fin_cases i
    · change signValue sign * Real.sqrt (1-q.val.val (p 1)^2-q.val.val (p 2)^2) = q.val.val (p 0)
      rw [squared,Real.sqrt_sq_eq_abs]
      cases sign
      · have positive : 0 < q.val.val (p 0) := by simpa [signValue] using signed
        simp [signValue,abs_of_pos positive]
      · have negative : q.val.val (p 0) < 0 := by simpa [signValue] using signed
        simp [signValue,abs_of_neg negative]
    · rfl
    · rfl
  right_inv uv := by
    apply Subtype.ext
    apply Prod.ext
    · exact diamondSpherePoint_coordinates p sign uv 1
    · exact diamondSpherePoint_coordinates p sign uv 2
  continuous_toFun := by
    apply Continuous.subtype_mk
    have coords : Continuous (fun x : sphereAxisCap axis sign => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_apply (A := fun _ : Corner => ℝ) (p 1)).comp coords).prodMk
      ((continuous_apply (A := fun _ : Corner => ℝ) (p 2)).comp coords)
  continuous_invFun := (diamondSpherePoint_continuous p sign).subtype_mk _

private def signedRayCoordinate (ray : SignedAxis) (k : Corner) : ℝ :=
  if k = ray.1 then signValue ray.2 else 0

private noncomputable def actualSectorRay (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (which : Corner) : SignedAxis :=
  let chart := chosenRootChart w.1 w.2.val i
  let j := orientedLinkCoordinates w.1 (linkSlotAt i) which
  (chart.val.2.1 j,chart.val.2.2 j)

/-- Away from the center coordinate the actual developed sector is the
linear combination of its two signed boundary rays. -/
private theorem actual_sector_transverse_coordinates (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : HalfQuarterDisk)
    (k : Corner) (transverse : k ≠ axis) :
    (completedDevelopment (mapLiftedQuarter axis sign w i q).val).val k =
      q.val.val.1 * signedRayCoordinate (actualSectorRay axis sign w i 1) k +
      q.val.val.2 * signedRayCoordinate (actualSectorRay axis sign w i 2) k := by
  let chart := chosenRootChart w.1 w.2.val i
  let point := (chosenQuarterPoint w.1 i q).val.val
  let p := orientedLinkCoordinates w.1 (linkSlotAt i)
  let P := p.trans chart.val.2.1
  have axisEq : P 0 = axis := by
    change chart.val.2.1 (p 0) = axis
    rw [show p 0 = linkCornerAt w.1 i from oriented_link_coordinate_center w.1 (linkSlotAt i)]
    rw [← (chosen_chart_coordinates axis sign w i).1]
    exact chart.val.2.1.apply_symm_apply axis
  have separate : P 1 ≠ P 2 := fun eq => (by decide : (1 : Corner) ≠ 2) (P.injective eq)
  have coordinateAt (j : Corner) :
      (inSphere chart point).val (P j) = signValue (chart.val.2.2 (p j)) * point.val (p j) := by
    change signValue (chart.val.2.2 (chart.val.2.1.symm (chart.val.2.1 (p j)))) *
      point.val (chart.val.2.1.symm (chart.val.2.1 (p j))) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨j,rfl⟩ := P.surjective k
  have ⟨u,v⟩ := chosenQuarterPoint_coordinates w.1 i q
  change (inSphere chart point).val (P j) =
    q.val.val.1 * (if P j = P 1 then signValue (chart.val.2.2 (p 1)) else 0) +
    q.val.val.2 * (if P j = P 2 then signValue (chart.val.2.2 (p 2)) else 0)
  rw [coordinateAt]
  fin_cases j
  · exact (transverse axisEq).elim
  · change signValue (chart.val.2.2 (p 1)) * point.val (p 1) =
      q.val.val.1 * (if P 1 = P 1 then signValue (chart.val.2.2 (p 1)) else 0) +
      q.val.val.2 * (if P 1 = P 2 then signValue (chart.val.2.2 (p 2)) else 0)
    simp only [ite_eq_right separate, mul_zero, add_zero]
    rw [show point.val (p 1) = q.val.val.1 from u]
    exact mul_comm _ _
  · change signValue (chart.val.2.2 (p 2)) * point.val (p 2) =
      q.val.val.1 * (if P 2 = P 1 then signValue (chart.val.2.2 (p 1)) else 0) +
      q.val.val.2 * (if P 2 = P 2 then signValue (chart.val.2.2 (p 2)) else 0)
    simp only [ite_eq_right separate.symm, mul_zero, zero_add]
    rw [show point.val (p 2) = q.val.val.2 from v]
    exact mul_comm _ _

private def targetLinkRay (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12)
    (outgoing : Bool) : Option SignedAxis :=
  let localAxis := orientedLinkCorner v (linkSlotAt i) (if outgoing then 2 else 1)
  (linkChartAt v p t i).map fun chart => (chart.2.1 localAxis, chart.2.2 localAxis)

/-- The actual outgoing signed ray in one sector is the incoming signed ray
of its successor, including the return from sector twelve to sector one. -/
private theorem target_link_rays_match :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12),
      targetLinkRay v p t i true = targetLinkRay v p t (i+1) false := by
  decide +kernel

/-- The ordered boundary rays of the actual developing sectors repeat with
period four along the twelve-sector lifted link. -/
private theorem target_link_ray_period_four :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12) (side : Bool),
      targetLinkRay v p t i side =
        targetLinkRay v p t (Fin.castLE (by decide) (sphereSector i)) side := by
  decide +kernel

private theorem target_link_four_incoming_rays_distinct :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs),
      Function.Injective (fun i : Fin 4 => targetLinkRay v p t (Fin.castLE (by decide) i) false) := by
  unfold Function.Injective
  decide +kernel

private def oppositeSignedRay (a : SignedAxis) : SignedAxis := (a.1,!a.2)

/-- Two steps around the developed link reverse a boundary ray's sign while
retaining its coordinate axis. -/
private theorem target_link_two_steps_reverse_ray :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12) (side : Bool),
      targetLinkRay v p t (i+2) side =
        (targetLinkRay v p t i side).map oppositeSignedRay := by
  decide +kernel

private theorem target_link_first_two_use_distinct_axes :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs),
      (targetLinkRay v p t 0 false).map Prod.fst ≠
        (targetLinkRay v p t 0 true).map Prod.fst := by
  decide +kernel

private def fourSignedRays (first second : Option SignedAxis) (k : Fin 4) : Option SignedAxis :=
  ![first,second,first.map oppositeSignedRay,second.map oppositeSignedRay] k

/-- The ordered target rays follow the four rays determined by the first
two axes, with the last twelve-sector ray glued back to the first. -/
private theorem actual_target_rays_at_residue :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12) (outgoing : Bool),
      targetLinkRay v p t i outgoing =
        fourSignedRays (targetLinkRay v p t 0 false) (targetLinkRay v p t 0 true)
          (sphereSector i + if outgoing then 1 else 0) := by
  decide +kernel

private def fourActualRays (first second : SignedAxis) (k : Fin 4) : SignedAxis :=
  ![first,second,oppositeSignedRay first,oppositeSignedRay second] k

private theorem actual_ray_option (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (outgoing : Bool) :
    targetLinkRay w.1 w.2.val.val.val.1 w.2.val.val.val.2 i outgoing =
      some (actualSectorRay axis sign w i (if outgoing then 2 else 1)) := by
  unfold targetLinkRay
  rw [chosen_root_chart_index w.1 w.2.val i]
  rfl

private theorem four_rays_option (x y : SignedAxis) (k : Fin 4) :
    fourSignedRays (some x) (some y) k = some (fourActualRays x y k) := by
  fin_cases k <;> rfl

private theorem actual_sector_ray_residue (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (outgoing : Bool) :
    actualSectorRay axis sign w i (if outgoing then 2 else 1) =
      fourActualRays (actualSectorRay axis sign w 0 1) (actualSectorRay axis sign w 0 2)
        (sphereSector i + if outgoing then 1 else 0) := by
  have result := actual_target_rays_at_residue w.1 w.2.val.val.val.1 w.2.val.val.val.2 i outgoing
  rw [actual_ray_option axis sign w i outgoing,actual_ray_option axis sign w 0 false,
    actual_ray_option axis sign w 0 true,four_rays_option] at result
  exact Option.some.inj result

/-- In every actual lifted sector the two transverse coordinates are carried
to the corresponding pair in the four-sector target circle, by reduction
of the sector index modulo four. -/
private theorem actual_cap_angular_residue (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign)
    (i : Fin 12) (q : HalfQuarterDisk) (k : Corner) (offAxis : k ≠ axis) :
    let rays := fourActualRays (actualSectorRay axis sign w 0 1) (actualSectorRay axis sign w 0 2)
    (completedDevelopment (mapLiftedQuarter axis sign w i q).val).val k =
      q.val.val.1 * signedRayCoordinate (rays (sphereSector i)) k +
      q.val.val.2 * signedRayCoordinate (rays (sphereSector i+1)) k := by
  dsimp only
  rw [actual_sector_transverse_coordinates axis sign w i q k offAxis]
  have incoming := actual_sector_ray_residue axis sign w i false
  have outgoing := actual_sector_ray_residue axis sign w i true
  simp only [Bool.false_eq_true,ite_false,add_zero] at incoming
  simp only [ite_true] at outgoing
  rw [incoming,outgoing]

def targetRotation (i : Fin 4) (uv : ℝ × ℝ) : ℝ × ℝ :=
  ![uv,(-uv.2,uv.1),(-uv.1,-uv.2),(uv.2,-uv.1)] i

def coordinatesInRayBasis (first second : SignedAxis) (y : Corner → ℝ) : ℝ × ℝ :=
  (signValue first.2 * y first.1, signValue second.2 * y second.1)

private theorem signValue_opposite (s : Bool) : signValue (!s) = -signValue s := by
  cases s <;> norm_num [signValue]

private theorem rotated_ray_combination (first second : SignedAxis) (distinct : first.1 ≠ second.1)
    (i : Fin 4) (uv : ℝ × ℝ) :
    coordinatesInRayBasis first second (fun k =>
      uv.1 * signedRayCoordinate (fourActualRays first second i) k +
      uv.2 * signedRayCoordinate (fourActualRays first second (i+1)) k) =
      targetRotation i uv := by
  rcases first with ⟨a,s⟩
  rcases second with ⟨b,t⟩
  have rs : signValue s * signValue s = 1 := (pow_two (signValue s)).symm.trans (signValue_sq s)
  have rt : signValue t * signValue t = 1 := (pow_two (signValue t)).symm.trans (signValue_sq t)
  have ab : a ≠ b := distinct
  have ba := Ne.symm ab
  fin_cases i <;>
    apply Prod.ext <;>
    simp [coordinatesInRayBasis, signedRayCoordinate, fourActualRays, oppositeSignedRay,
      targetRotation, ab, ba, signValue_opposite] <;>
    ring_nf <;>
    have ss := signValue_sq s <;> have tt := signValue_sq t <;>
    simp [ss,tt]

private theorem first_rays_transverse (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    let first := actualSectorRay axis sign w 0 1
    let second := actualSectorRay axis sign w 0 2
    first.1 ≠ axis ∧ second.1 ≠ axis ∧ first.1 ≠ second.1 := by
  let chart := chosenRootChart w.1 w.2.val 0
  let p := orientedLinkCoordinates w.1 (linkSlotAt 0)
  let chosen := p.trans chart.val.2.1
  have atAxis : chosen 0 = axis := by
    change chart.val.2.1 (p 0) = axis
    rw [show p 0 = linkCornerAt w.1 0 from oriented_link_coordinate_center w.1 (linkSlotAt 0)]
    rw [← (chosen_chart_coordinates axis sign w 0).1]
    exact chart.val.2.1.apply_symm_apply axis
  change chosen 1 ≠ axis ∧ chosen 2 ≠ axis ∧ chosen 1 ≠ chosen 2
  rw [← atAxis]
  exact ⟨fun eq => (by decide : (1 : Corner) ≠ 0) (chosen.injective eq),
    fun eq => (by decide : (2 : Corner) ≠ 0) (chosen.injective eq),
    fun eq => (by decide : (1 : Corner) ≠ 2) (chosen.injective eq)⟩

/-- After choosing the first two signed target rays as axes, each actual
lifted sector develops by the quarter turn indexed by its residue modulo four. -/
theorem actual_cap_quarter_rotation (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : HalfQuarterDisk) :
    let first := actualSectorRay axis sign w 0 1
    let second := actualSectorRay axis sign w 0 2
    coordinatesInRayBasis first second
      (completedDevelopment (mapLiftedQuarter axis sign w i q).val).val =
      targetRotation (sphereSector i) q.val.val := by
  dsimp only
  have ⟨first,second,distinct⟩ := first_rays_transverse axis sign w
  unfold coordinatesInRayBasis
  rw [actual_cap_angular_residue axis sign w i q _ first, actual_cap_angular_residue axis sign w i q _ second]
  exact rotated_ray_combination _ _ distinct (sphereSector i) q.val.val

private def mirrorDiamond (s t : Bool) (x : SignedHalfDiamond) : SignedHalfDiamond := by
  refine ⟨(signValue s * x.val.1,signValue t * x.val.2), ?_⟩
  change |signValue s * x.val.1| + |signValue t * x.val.2| < 1/2
  simp only [abs_mul,abs_signValue,one_mul]
  exact x.property

private theorem mirrorDiamond_involutive (s t : Bool) : Function.Involutive (mirrorDiamond s t) := by
  intro x
  apply Subtype.ext
  apply Prod.ext
  · change signValue s * (signValue s * x.val.1) = x.val.1
    rw [← mul_assoc,← pow_two,signValue_sq,one_mul]
  · change signValue t * (signValue t * x.val.2) = x.val.2
    rw [← mul_assoc,← pow_two,signValue_sq,one_mul]

private theorem mirrorDiamond_continuous (s t : Bool) : Continuous (mirrorDiamond s t) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

private def mirrorDiamondCoordinates (s t : Bool) : SignedHalfDiamond ≃ₜ SignedHalfDiamond where
  toFun := mirrorDiamond s t
  invFun := mirrorDiamond s t
  left_inv := mirrorDiamond_involutive s t
  right_inv := mirrorDiamond_involutive s t
  continuous_toFun := mirrorDiamond_continuous s t
  continuous_invFun := mirrorDiamond_continuous s t

noncomputable def targetAxisBasis (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) : Equiv.Perm Corner :=
  (orientedLinkCoordinates w.1 (linkSlotAt 0)).trans (chosenRootChart w.1 w.2.val 0).val.2.1

theorem targetAxisBasis_at_center (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) : targetAxisBasis axis sign w 0 = axis := by
  let chart := chosenRootChart w.1 w.2.val 0
  let p := orientedLinkCoordinates w.1 (linkSlotAt 0)
  change chart.val.2.1 (p 0) = axis
  rw [show p 0 = linkCornerAt w.1 0 from oriented_link_coordinate_center w.1 (linkSlotAt 0)]
  rw [← (chosen_chart_coordinates axis sign w 0).1]
  exact chart.val.2.1.apply_symm_apply axis

noncomputable def normalized_target_cap (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) : sphereAxisCap axis sign ≃ₜ SignedHalfDiamond :=
  (signed_cap_diamond axis (targetAxisBasis axis sign w) (targetAxisBasis_at_center axis sign w) sign).trans
    (mirrorDiamondCoordinates (actualSectorRay axis sign w 0 1).2 (actualSectorRay axis sign w 0 2).2)

theorem normalized_target_cap_coordinates (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (s : sphereAxisCap axis sign) :
    (normalized_target_cap axis sign w s).val =
      coordinatesInRayBasis (actualSectorRay axis sign w 0 1) (actualSectorRay axis sign w 0 2) s.val.val := rfl

abbrev CanonicalQuarterPoint := {q : HalfQuarterDisk // 0 < q.val.val.1}

private def relativeQuarterTest (i : Fin 4) (uv : ℝ × ℝ) : Prop :=
  ![0 < uv.1 ∧ 0 ≤ uv.2,uv.1 ≤ 0 ∧ 0 < uv.2,uv.1 < 0 ∧ uv.2 ≤ 0,0 ≤ uv.1 ∧ uv.2 < 0] i

private theorem relative_quarter_unique (uv : ℝ × ℝ) (nonzero : uv ≠ (0,0)) :
    ∃! i : Fin 4, relativeQuarterTest i uv := by
  obtain ⟨u,v⟩ := uv
  by_cases a : 0 < u
  · by_cases b : 0 ≤ v
    · refine ⟨0,⟨a,b⟩,?_⟩
      intro i belongs
      fin_cases i <;> simp [relativeQuarterTest] at belongs ⊢ <;> linarith
    · have neg : v < 0 := lt_of_not_ge b
      refine ⟨3,⟨a.le,neg⟩,?_⟩
      intro i belongs
      fin_cases i <;> simp [relativeQuarterTest] at belongs ⊢ <;> linarith
  · by_cases b : 0 < v
    · refine ⟨1,⟨le_of_not_gt a,b⟩,?_⟩
      intro i belongs
      fin_cases i <;> simp [relativeQuarterTest] at belongs ⊢ <;> linarith
    · by_cases negative : u < 0
      · refine ⟨2,⟨negative,le_of_not_gt b⟩,?_⟩
        intro i belongs
        fin_cases i <;> simp [relativeQuarterTest] at belongs ⊢ <;> linarith
      · have u0 : u = 0 := le_antisymm (le_of_not_gt a) (le_of_not_gt negative)
        have vnonzero : v ≠ 0 := fun v0 => nonzero (Prod.ext u0 v0)
        have vneg : v < 0 := lt_of_le_of_ne (le_of_not_gt b) vnonzero
        refine ⟨3,⟨u0.ge,vneg⟩,?_⟩
        intro i belongs
        fin_cases i <;> simp [relativeQuarterTest] at belongs ⊢ <;> linarith

private theorem rotate_undo (i : Fin 4) (x : ℝ × ℝ) :
    targetRotation i (targetRotation (-i) x) = x ∧ targetRotation (-i) (targetRotation i x) = x := by
  fin_cases i <;> simp [targetRotation, Fin.neg_def]

private theorem inverse_quarter_is_positive (i : Fin 4) (z : SignedHalfDiamond)
    (inSector : relativeQuarterTest i z.val) :
    let uv := targetRotation (-i) z.val
    0 < uv.1 ∧ 0 ≤ uv.2 ∧ uv.1^2 + uv.2^2 < 1 ∧ uv.1 + uv.2 < (1/2 : ℝ) := by
  have absRadius : |z.val.1| + |z.val.2| < (1/2 : ℝ) := z.property
  have squares : z.val.1^2 + z.val.2^2 < 1 := by
    have positive := add_nonneg (abs_nonneg z.val.1) (abs_nonneg z.val.2)
    have bound := pow_lt_pow_left₀ absRadius positive (by decide : 2 ≠ 0)
    nlinarith [mul_nonneg (abs_nonneg z.val.1) (abs_nonneg z.val.2),
      sq_abs z.val.1,sq_abs z.val.2]
  fin_cases i <;> simp [relativeQuarterTest,targetRotation,Fin.neg_def] at inSector ⊢
  · have h := absRadius
    rw [abs_of_pos inSector.1,abs_of_nonneg inSector.2] at h
    exact ⟨inSector.1,inSector.2,squares,by simpa [one_div] using h⟩
  · have h := absRadius
    rw [abs_of_nonpos inSector.1,abs_of_pos inSector.2] at h
    exact ⟨inSector.2,by linarith [inSector.1],by linarith,by linarith⟩
  · have h := absRadius
    rw [abs_of_neg inSector.1,abs_of_nonpos inSector.2] at h
    exact ⟨by linarith [inSector.1],by linarith [inSector.2],by linarith,by linarith⟩
  · have h := absRadius
    rw [abs_of_nonneg inSector.1,abs_of_neg inSector.2] at h
    exact ⟨by linarith [inSector.2],inSector.1,by linarith,by linarith⟩

private theorem rotated_positive_quarter (i : Fin 4) (q : CanonicalQuarterPoint) :
    relativeQuarterTest i (targetRotation i q.val.val.val) := by
  have a := q.property
  have b := q.val.val.property.2.1
  fin_cases i <;> simp [relativeQuarterTest,targetRotation,a,b]

theorem canonical_quarter_preimage (z : SignedHalfDiamond) (nonzero : z.val ≠ (0,0)) :
    ∃! source : Σ _ : Fin 4, CanonicalQuarterPoint,
      targetRotation source.1 source.2.val.val.val = z.val := by
  obtain ⟨i,inside,unique⟩ := relative_quarter_unique z.val nonzero
  let uv := targetRotation (-i) z.val
  have ⟨positive,nonnegative,squares,small⟩ := inverse_quarter_is_positive i z inside
  let point : CanonicalQuarterPoint := ⟨⟨⟨uv,positive.le,nonnegative,squares⟩,small⟩,positive⟩
  have arrival : targetRotation i uv = z.val := (rotate_undo i z.val).1
  refine ⟨⟨i,point⟩,arrival,?_⟩
  rintro ⟨j,other⟩ same
  have sector : relativeQuarterTest j z.val := same ▸ rotated_positive_quarter j other
  have index : j = i := unique j sector
  subst j
  apply congrArg (Sigma.mk i)
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have back := congrArg (targetRotation (-i)) same
  rw [(rotate_undo i other.val.val.val).2] at back
  exact back

def diamondRadius (z : ℝ × ℝ) : ℝ := |z.1| + |z.2|

private theorem diamond_radius_rotated (i : Fin 4) (z : ℝ × ℝ) :
    diamondRadius (targetRotation i z) = diamondRadius z := by
  fin_cases i <;> simp [diamondRadius,targetRotation,add_comm]

private theorem target_rotation_continuous (i : Fin 4) : Continuous (targetRotation i) := by
  fin_cases i
  · exact continuous_id
  · exact continuous_snd.neg.prodMk continuous_fst
  · exact continuous_fst.neg.prodMk continuous_snd.neg
  · exact continuous_snd.prodMk continuous_fst.neg

private abbrev DiamondLink := {z : ℝ × ℝ // diamondRadius z = 1}

private def rotateLinkSector (s : LinkSectorPoint 4) : DiamondLink :=
  ⟨targetRotation s.1 (1-s.2.val,s.2.val),by
    rw [diamond_radius_rotated]
    unfold diamondRadius
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr s.2.property.2),abs_of_nonneg s.2.property.1]
    ring⟩

private theorem target_sector_endpoints (i : Fin 4) :
    rotateLinkSector ⟨i,linkFinish⟩ = rotateLinkSector ⟨linkSucc i,linkStart⟩ := by
  apply Subtype.ext
  fin_cases i <;> norm_num [rotateLinkSector,linkFinish,linkStart,linkSucc,targetRotation]

private def diamondLinkProjection : Quot (JoinLinkEnds 4) → DiamondLink :=
  Quot.lift rotateLinkSector (by intro a b same; cases same; apply target_sector_endpoints)

private theorem diamond_link_projection_continuous : Continuous diamondLinkProjection := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  apply Continuous.subtype_mk
  exact (target_rotation_continuous i).comp
    ((continuous_const.sub (continuous_subtype_val : Continuous (fun t : LinkInterval => t.val))).prodMk
      continuous_subtype_val)

private theorem diamond_link_normal_class (i : Fin 4) (t : LinkInterval) (endOpen : t.val < 1) :
    relativeQuarterTest i (rotateLinkSector ⟨i,t⟩).val := by
  have a : 0 < 1-t.val := sub_pos.mpr endOpen
  have b := t.property.1
  fin_cases i <;> simp [relativeQuarterTest,rotateLinkSector,targetRotation,a,b,endOpen]

private theorem diamond_link_projection_injective : Function.Injective diamondLinkProjection := by
  intro a b same
  induction a using Quot.inductionOn with | _ a =>
  induction b using Quot.inductionOn with | _ b =>
  obtain ⟨⟨i,t⟩,endT,atA⟩ := normalize_link_endpoint a
  obtain ⟨⟨j,u⟩,endU,atB⟩ := normalize_link_endpoint b
  rw [atA,atB] at same ⊢
  have coords : (rotateLinkSector ⟨i,t⟩).val = (rotateLinkSector ⟨j,u⟩).val :=
    congrArg Subtype.val same
  have nonzero : (rotateLinkSector ⟨i,t⟩).val ≠ (0,0) := by
    intro h
    have radius := (rotateLinkSector ⟨i,t⟩).property
    rw [h] at radius
    norm_num [diamondRadius] at radius
  obtain ⟨index,_,unique⟩ := relative_quarter_unique _ nonzero
  have ieq : i = index := unique i (diamond_link_normal_class i t endT)
  have jeq : j = index := unique j (coords ▸ diamond_link_normal_class j u endU)
  subst i
  subst j
  have atSource := congrArg (targetRotation (-index)) coords
  change targetRotation (-index) (targetRotation index (1-t.val,t.val)) =
    targetRotation (-index) (targetRotation index (1-u.val,u.val)) at atSource
  rw [(rotate_undo index _).2,(rotate_undo index _).2] at atSource
  have eq : t = u := Subtype.ext (congrArg Prod.snd atSource)
  rw [eq]

private theorem diamond_link_projection_surjective : Function.Surjective diamondLinkProjection := by
  intro z
  have nonzero : z.val ≠ (0,0) := by
    intro h
    have radius := z.property
    rw [h] at radius
    norm_num [diamondRadius] at radius
  obtain ⟨i,inside,_⟩ := relative_quarter_unique _ nonzero
  let uv := targetRotation (-i) z.val
  have undo : targetRotation i uv = z.val := (rotate_undo i z.val).1
  have positive : 0 < uv.1 ∧ 0 ≤ uv.2 := by
    fin_cases i <;> simp [uv,relativeQuarterTest,targetRotation,Fin.neg_def] at inside ⊢ <;>
      obtain ⟨h₁,h₂⟩ := inside <;> exact ⟨by linarith,by linarith⟩
  have rad : uv.1 + uv.2 = 1 := by
    have h : diamondRadius uv = 1 := (diamond_radius_rotated (-i) z.val).trans z.property
    simpa only [diamondRadius,abs_of_pos positive.1,abs_of_nonneg positive.2] using h
  let t : LinkInterval := ⟨uv.2,positive.2,by linarith [positive.1]⟩
  refine ⟨Quot.mk _ ⟨i,t⟩,Subtype.ext ?_⟩
  change targetRotation i (1-uv.2,uv.2) = z.val
  have eq : (1-uv.2,uv.2) = uv := Prod.ext (by linarith) rfl
  rw [eq,undo]

private noncomputable def diamondLinkHomeomorphism : AddCircle (4 : ℝ) ≃ₜ DiamondLink := by
  letI : CompactSpace LinkInterval := compactSpace_Icc (0 : ℝ) 1
  let quotientToDiamond := (Equiv.ofBijective _ ⟨diamond_link_projection_injective,
    diamond_link_projection_surjective⟩).toHomeomorphOfContinuousClosed
      diamond_link_projection_continuous diamond_link_projection_continuous.isClosedMap
  exact (glued_link_circle_homeomorphism (by decide : 0 < 4)).symm.trans quotientToDiamond

private theorem diamond_link_angular_coordinates (i : Fin 4) (t : LinkInterval) :
    diamondLinkHomeomorphism (↑((i.val : ℝ)+t.val) : AddCircle (4 : ℝ)) =
      rotateLinkSector ⟨i,t⟩ := by
  let angle := glued_link_circle_homeomorphism (by decide : 0 < 4)
  let q := Quot.mk (JoinLinkEnds 4) ⟨i,t⟩
  have atAngle : angle q = (↑((i.val : ℝ)+t.val) : AddCircle (4 : ℝ)) :=
    glued_link_circle_coordinates (by decide : 0 < 4) i t
  rw [← atAngle]
  change diamondLinkProjection (angle.symm (angle q)) = _
  rw [angle.symm_apply_apply]
  rfl

private def scaleDiamond (r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (r*z.1,r*z.2)

private theorem diamond_radius_scaled (r : ℝ) (z : ℝ × ℝ) :
    diamondRadius (scaleDiamond r z) = |r| * diamondRadius z := by
  unfold scaleDiamond diamondRadius
  simp only [abs_mul,mul_add]

private theorem continuous_scale_diamond : Continuous (fun rz : ℝ × (ℝ × ℝ) => scaleDiamond rz.1 rz.2) :=
  (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_fst.mul (continuous_snd.comp continuous_snd))

theorem continuous_diamond_radius : Continuous diamondRadius :=
  continuous_fst.abs.add continuous_snd.abs

abbrev PuncturedDiamond := {z : SignedHalfDiamond // 0 < diamondRadius z.val}

private noncomputable def target_polar_inverse (r : HalfOpenRadius) (z : DiamondLink) : PuncturedDiamond := by
  have rad : diamondRadius (scaleDiamond r.val.val z.val) = r.val.val := by
    rw [diamond_radius_scaled,z.property,mul_one,abs_of_pos r.val.property.1]
  refine ⟨⟨scaleDiamond r.val.val z.val,?_⟩,?_⟩
  · change diamondRadius (scaleDiamond r.val.val z.val) < 1/2
    rw [rad]
    exact r.property
  · change 0 < diamondRadius (scaleDiamond r.val.val z.val)
    rw [rad]
    exact r.val.property.1

private noncomputable def diamondPolarCoordinate : PuncturedDiamond ≃ₜ HalfOpenRadius × DiamondLink where
  toFun z := (⟨⟨diamondRadius z.val.val,z.property,lt_trans z.val.property (by norm_num)⟩,
      z.val.property⟩,
    ⟨scaleDiamond (diamondRadius z.val.val)⁻¹ z.val.val,by
      rw [diamond_radius_scaled,abs_of_pos (inv_pos.mpr z.property),inv_mul_cancel₀ z.property.ne']⟩)
  invFun p := target_polar_inverse p.1 p.2
  left_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change scaleDiamond (diamondRadius z.val.val)
      (scaleDiamond (diamondRadius z.val.val)⁻¹ z.val.val) = z.val.val
    apply Prod.ext <;> simp [scaleDiamond,z.property.ne']
  right_inv := by
    rintro ⟨r,z⟩
    have rad : diamondRadius (scaleDiamond r.val.val z.val) = r.val.val := by
      rw [diamond_radius_scaled,z.property,mul_one,abs_of_pos r.val.property.1]
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext rad)
    · apply Subtype.ext
      change scaleDiamond (diamondRadius (scaleDiamond r.val.val z.val))⁻¹
        (scaleDiamond r.val.val z.val) = z.val
      rw [rad]
      apply Prod.ext <;> simp [scaleDiamond,r.val.property.1.ne']
  continuous_toFun := by
    have proj : Continuous (fun z : PuncturedDiamond => z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have radius := continuous_diamond_radius.comp proj
    exact (radius.subtype_mk _ |>.subtype_mk _).prodMk
      ((continuous_scale_diamond.comp ((radius.inv₀ (fun z => z.property.ne')).prodMk proj)).subtype_mk _)
  continuous_invFun := by
    have radius : Continuous (fun p : HalfOpenRadius × DiamondLink => p.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    have xy : Continuous (fun p : HalfOpenRadius × DiamondLink => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_scale_diamond.comp (radius.prodMk xy)).subtype_mk _).subtype_mk _

/-- Radial coordinates on the punctured developed target with a four-sector link. -/
noncomputable def target_punctured_diamond_coordinates : PuncturedDiamond ≃ₜ HalfOpenRadius × AddCircle (4 : ℝ) :=
  diamondPolarCoordinate.trans (Homeomorph.prodCongr (Homeomorph.refl _) diamondLinkHomeomorphism.symm)

private theorem scale_diamond_rotation (i : Fin 4) (r : ℝ) (z : ℝ × ℝ) :
    scaleDiamond r (targetRotation i z) = targetRotation i (scaleDiamond r z) := by
  fin_cases i <;> simp [scaleDiamond,targetRotation,mul_neg]

theorem target_punctured_diamond_angular_representative (r : HalfOpenRadius) (i : Fin 4) (t : LinkInterval) :
    (target_punctured_diamond_coordinates.symm (r,(↑((i.val : ℝ)+t.val) : AddCircle (4 : ℝ)))).val.val =
      targetRotation i (r.val.val * (1-t.val),r.val.val*t.val) := by
  change scaleDiamond r.val.val
    (diamondLinkHomeomorphism (↑((i.val : ℝ)+t.val) : AddCircle (4 : ℝ))).val = _
  rw [diamond_link_angular_coordinates,show (rotateLinkSector ⟨i,t⟩).val =
    targetRotation i (1-t.val,t.val) from rfl,scale_diamond_rotation]
  rfl

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
