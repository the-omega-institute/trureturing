import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the common cubic correction of the depth infima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open SignedDirectionGain (gapDirection)
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let b := leadingGap rho 1
    let F := centeredProfile A b D 0
    let P := sInf (F '' Ioi 0)
    let H (t : ℝ) (x d : ℝ × ℝ) := readH (rho, t^5, x, d)
    let I (t : ℝ) := sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => H t p.1 p.2) '' cappedUnitDirections)
    let IAnti (t : ℝ) := sInf ((fun x => H t x (-(Real.sqrt 2/2),Real.sqrt 2/2)) '' depthTriangle 1)
    ∃ z > 0, F z = P ∧
      let L := -z^3 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        - deriv (leadingGap rho) 1 / z^2
      Tendsto (fun t => (IAnti t - diagonalCurvature rho 1 - t^2 * P)/t^3) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun t => (I t - diagonalCurvature rho 1 - t^2 * P)/t^3) (𝓝[>] 0) (𝓝 L)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, hInterval, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨z, _, _, hLim, _⟩ := law hRoot
  let F := centeredProfile (anchorScaleCoefficient rho 1) (leadingGap rho 1)
    (radialCoefficient rho rho 1) 0
  let P := sInf (F '' Ioi 0)
  let d := diagonalCurvature rho 1
  let L := -z^3 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
    - deriv (leadingGap rho) 1 / z^2
  have hZero : Tendsto (fun t : ℝ => (0 - d - t^2 * P)/t^3) (𝓝[>] 0) (𝓝 L) := by
    have hImage : ((fun _ : ℝ × ℝ => (0 : ℝ)) '' depthTriangle 1) = {0} := by
      ext k
      simp only [mem_image,mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨(1/2,1),⟨by norm_num,by norm_num,le_rfl⟩,rfl⟩
    change Tendsto (fun t : ℝ =>
      (sInf ((fun _ : ℝ × ℝ => (0 : ℝ)) '' depthTriangle 1) - d - t^2 * P)/t^3) _ _ at hLim
    rwa [hImage,csInf_singleton] at hLim
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hNum : Tendsto (fun t : ℝ => 0 - d - t^2 * P) (𝓝[>] 0) (𝓝 0) := by
    have h := hZero.mul (hT.pow 3)
    rw [zero_pow (by decide : (3 : ℕ) ≠ 0),mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt (show 0 < t from ht)))
  have hAt : Tendsto (fun t : ℝ => 0 - d - t^2 * P) (𝓝[>] 0) (𝓝 (-d)) := by
    have h := (tendsto_const_nhds (x := (0 : ℝ) - d)).sub ((hT.pow 2).mul_const P)
    simpa using h
  have hd : d = 0 := by
    have hh := tendsto_nhds_unique hAt hNum
    linarith only [hh]
  have hrho : rho < 1 := hInterval.2.trans (by norm_num)
  have hPos : 0 < d := by
    unfold d diagonalCurvature
    exact div_pos (by nlinarith only [sq_nonneg (rho-7/12)])
      (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hrho))
  exact hPos.ne' hd

noncomputable def cubicInfimaFamily :
    Registration arena (type_of% @cubic_depth_infima) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubic_depth_infima, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def cubicInfimaAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubic_depth_infima) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima.cubic_depth_infima.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima.cubicInfimaFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨cubicInfimaFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private noncomputable def pathArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {c z : ℝ} (hc : c ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator c = 0) (hz : 0 < z)
    {r q : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 z)) (hq : Tendsto q (𝓝[>] 0) (𝓝 z)),
    let x (t : ℝ) := (1-t*q t-t*r t,1-t*q t+t*r t)
    let F (t : ℝ) := anchorScaleCoefficient c 1 * (r t)^2
      + radialCoefficient c c 1 * (q t)^2 + leadingGap c 1 / (r t)^3
    (∀ᶠ t in 𝓝[>] 0, x t ∈ depthTriangle 1) →
    Tendsto (fun t => (readH (c, t^5, x t, gapDirection) -
      diagonalCurvature c 1 - t^2 * F t) / t^3) (𝓝[>] 0)
      (𝓝 (-z^3 * (deriv (anchorScaleCoefficient c) 1 + deriv (radialCoefficient c c) 1)
        - deriv (leadingGap c) 1 / z^2))

private theorem zero_path_rejected : ¬ pathArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, hi, hr, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hc : rho ∈ Ioo 0 1 := ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hi.1,
    hi.2.trans (by norm_num)⟩
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hFeas : ∀ᶠ t : ℝ in 𝓝[>] 0, (1-t*1-t*1,1-t*1+t*1) ∈ depthTriangle 1 := by
    filter_upwards [hPos, hT.eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
      with t ht hs
    exact ⟨by linarith only [hs], by linarith only [ht], by linarith⟩
  have hL := law hc hr zero_lt_one (r := fun _ => 1) (q := fun _ => 1)
    tendsto_const_nhds tendsto_const_nhds hFeas
  let P := anchorScaleCoefficient rho 1 * (1:ℝ)^2 + radialCoefficient rho rho 1 * (1:ℝ)^2
    + leadingGap rho 1/(1:ℝ)^3
  let d := diagonalCurvature rho 1
  have hZero := hL.mul (hT.pow 3)
  simp only [zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero] at hZero
  have hNum : Tendsto (fun t : ℝ => 0-d-t^2*P) (𝓝[>] 0) (𝓝 0) := by
    apply hZero.congr'
    filter_upwards [hPos] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')
  have hAt : Tendsto (fun t : ℝ => 0-d-t^2*P) (𝓝[>] 0) (𝓝 (-d)) := by
    simpa using (tendsto_const_nhds (x := (0:ℝ)-d)).sub ((hT.pow 2).mul_const P)
  have hd := tendsto_nhds_unique hAt hNum
  have hD : 0 < d := by
    unfold d diagonalCurvature
    exact div_pos (by nlinarith only [sq_nonneg (rho-7/12)])
      (by simpa using mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr hc.2))
  linarith only [hd,hD]

noncomputable def cubicPathFamily :
    Registration pathArena (type_of% @cubic_along_depth_path) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubic_along_depth_path, zeroReadout, zero_path_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity pathArena.Law
    actual zeroReadout zero_path_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def cubicPathAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubic_along_depth_path) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima.cubic_along_depth_path.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima.cubicPathFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena⟩
  objectArena := .source ⟨pathArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pathArena ⟨cubicPathFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev gapSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ × ℝ → ℝ)

private noncomputable def gapActual : Realization gapSignature :=
  realize gapSignature (fun _ _ => gapSquareCoefficient) (fun e => nomatch e)

private noncomputable def gapZero : Realization gapSignature :=
  realize gapSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private noncomputable def gapArena : Arena where
  signature := gapSignature
  Law model := ∀ c m g : ℝ, model.readout () () c (m, g^2) = gapCoefficient c m g

private theorem gapZeroRejected : ¬ gapArena.Law gapZero := by
  intro h
  have hAt := h 0 1 0
  change (0 : ℝ) = gapCoefficient 0 1 0 at hAt
  norm_num [gapCoefficient] at hAt

private theorem gapDependence : ObservationalDependence gapSignature gapActual := by
  intro i
  cases i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro h
  have hAt := congrFun h ((1, 0) : ℝ × ℝ)
  change gapSquareCoefficient 0 (1, 0) = gapSquareCoefficient 1 (1, 0) at hAt
  norm_num [gapSquareCoefficient] at hAt

noncomputable def gapSquareFamily :
    Registration gapArena (type_of% @gap_square_coefficient_eq) where
  actual := gapActual
  bridge := Iff.rfl
  variation := ⟨@gap_square_coefficient_eq, gapZero, gapZeroRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity gapArena.Law
    gapActual gapZero gapZeroRejected
  dependence := gapDependence

set_option linter.style.longLine false in
noncomputable def gapSquareAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gap_square_coefficient_eq) (Realization gapSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima.gap_square_coefficient_eq.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima.gapSquareFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨gapSquareFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gapSignature gapActual.readout gapActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima
