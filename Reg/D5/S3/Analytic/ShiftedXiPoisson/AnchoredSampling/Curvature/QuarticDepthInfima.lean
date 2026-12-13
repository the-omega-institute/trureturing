import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the fourth-order corrections of the depth infima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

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
    let IAnti (t : ℝ) := sInf ((fun x => H t x gapDirection) '' depthTriangle 1)
    let G := H 0 (1, 1) meanDirection - H 0 (1, 1) gapDirection
    0 < G ∧ ∃ z > 0, F z = P ∧
      (∀ r > 0, F r = P → r = z) ∧ 2*(A+D)*z^5 = 3*b ∧
      let L := -z^3 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        - deriv (leadingGap rho) 1 / z^2
      let K := -2*D*z^2
      let S := boundaryProfile rho
      let M := -3*z^2*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        + 2*deriv (leadingGap rho) 1/z^3
      let Q := (fderiv ℝ ((fun p => fderiv ℝ S p (1, 0))) (0, z) (1, 0) -
        M^2 / (2*(A+D)+12*b/z^5))/2
      (∀ r > 0, fderiv ℝ S (0, r) (1, 0) =
        -r^3*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1) -
          deriv (leadingGap rho) 1/r^2) ∧
      fderiv ℝ (fun p => fderiv ℝ S p (0, 1)) (0, z) (1, 0) = M ∧ K < 0 ∧ Q-K^2/G < Q ∧
      Tendsto (fun t => (IAnti t - diagonalCurvature rho 1 - t^2*P - t^3*L)/t^4)
        (𝓝[>] 0) (𝓝 Q) ∧
      Tendsto (fun t => (I t - diagonalCurvature rho 1 - t^2*P - t^3*L)/t^4)
        (𝓝[>] 0) (𝓝 (Q-K^2/G))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hG := (law hRoot).1
  change (0 : ℝ) < 0 - 0 at hG
  simpa using hG

noncomputable def quarticInfimaFamily :
    Registration arena (type_of% @quartic_depth_infima) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quartic_depth_infima, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def quarticInfimaAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quartic_depth_infima) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima.quartic_depth_infima.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima.quarticInfimaFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨quarticInfimaFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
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

private noncomputable def shiftedReadout : Realization signature :=
  realize signature (fun _ _ input =>
    let (c,w,x,d) := input
    lineHessian (normalizeCost 1 0 w c) x d + 1) (fun e => nomatch e)

private noncomputable def normalizationArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {c t r q : ℝ}, anchorRadialNumerator c = 0 → 0 < t →
    depths (t,r,q) ∈ depthTriangle 1 →
    normalizedHessian c (t,r,q) =
      (readH (c,t^5,depths (t,r,q),gapDirection) - diagonalCurvature c 1) / t^2

private theorem shift_rejected : ¬ normalizationArena.Law shiftedReadout := by
  intro hShifted
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hx : depths (1, (1:ℝ)/4, (1:ℝ)/4) ∈ depthTriangle 1 := by
    refine ⟨?_,?_,?_⟩ <;> norm_num [depths]
  have hActual := normalized_matches_hessian hRoot zero_lt_one hx
  have hFalse := hShifted hRoot zero_lt_one hx
  change normalizedHessian rho (1, (1:ℝ)/4, (1:ℝ)/4) =
    ((lineHessian (normalizeCost 1 0 ((1:ℝ)^5) rho) (depths (1,(1:ℝ)/4,(1:ℝ)/4))
      gapDirection + 1) - diagonalCurvature rho 1) / (1:ℝ)^2 at hFalse
  norm_num only [one_pow, div_one] at hActual hFalse
  linarith only [hActual,hFalse]

noncomputable def normalizedHessianFamily :
    Registration normalizationArena (type_of% @normalized_matches_hessian) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_matches_hessian, shiftedReadout, shift_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity normalizationArena.Law
    actual shiftedReadout shift_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def normalizedHessianAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalized_matches_hessian) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima.normalized_matches_hessian.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima.normalizedHessianFamily
  realizationSource := none
  generated := false
  arena := .source ⟨normalizationArena⟩
  objectArena := .source ⟨normalizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normalizationArena ⟨normalizedHessianFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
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


private noncomputable def boundaryComparisonArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {c z : ℝ}, anchorRadialNumerator c = 0 → 0 < z →
    ∀ᶠ p in 𝓝 ((0, z, z) : ℝ × ℝ × ℝ),
      0 < p.1 → depths p ∈ depthTriangle 1 →
      let b := (p.1, p.2.1, p.2.1)
      depths b ∈ depthTriangle 1 ∧ (p.2.1 < p.2.2 →
        readH (c,p.1^5,depths b,gapDirection) <
        readH (c,p.1^5,depths p,gapDirection))

private theorem boundary_zero_rejected : ¬ boundaryComparisonArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let p (t : ℝ) : ℝ × ℝ × ℝ := (t, 1, 1+t)
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hOff : Tendsto (fun t : ℝ => 1+t) (𝓝[>] 0) (𝓝 1) := by
    simpa using hT.const_add 1
  have hP : Tendsto p (𝓝[>] 0) (𝓝 (0,1,1)) :=
    hT.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hOff)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hLocal := hP.eventually (law hRoot zero_lt_one)
  have hSmall := hT.eventually (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hFalse : ∀ᶠ _ : ℝ in 𝓝[>] (0:ℝ), False := by
    filter_upwards [hPos,hLocal,hSmall] with t ht htLaw htSmall
    have hTiny : t < 1/4 := htSmall
    have hSquare : t^2 ≤ t/4 := by nlinarith only [mul_le_mul_of_nonneg_left hTiny.le ht.le]
    have hFeasible : depths (p t) ∈ depthTriangle 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> dsimp [p,depths]
      · nlinarith only [hTiny,hSquare]
      · linarith only [ht]
      · nlinarith only [sq_nonneg t]
    have hLower := (htLaw ht hFeasible).2 (by change (1:ℝ) < 1+t; linarith only [ht])
    exact (lt_irrefl (0:ℝ)) hLower
  exact hFalse.exists.choose_spec

noncomputable def boundaryComparisonFamily :
    Registration boundaryComparisonArena (type_of% @actual_boundary_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_boundary_comparison, zeroReadout, boundary_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity boundaryComparisonArena.Law
    actual zeroReadout boundary_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def boundaryComparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_boundary_comparison) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima.actual_boundary_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima.boundaryComparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryComparisonArena⟩
  objectArena := .source ⟨boundaryComparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryComparisonArena ⟨boundaryComparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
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

private abbrev BoundarySample := ℝ × (ℝ × ℝ)

private abbrev boundarySignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => BoundarySample) (fun _ => ℝ)

private noncomputable def actualBoundary : Realization boundarySignature :=
  realize boundarySignature (fun _ _ p => boundaryProfile p.1 p.2) (fun e => nomatch e)

private noncomputable def zeroBoundary : Realization boundarySignature :=
  realize boundarySignature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def stationaryArena : Arena where
  signature := boundarySignature
  Law model :=
    let readS := model.readout () ()
    ∀ {rho z : ℝ}, anchorRadialNumerator rho = 0 → 0 < z →
    2*(anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1)*z^5 = 3*leadingGap rho 1 →
    let S (p : ℝ × ℝ) := readS (rho,p)
    ∃ m : ℝ → ℝ,
      m 0 = z ∧ ContDiffAt ℝ 2 m 0 ∧
      (∀ᶠ t in 𝓝 0, fderiv ℝ S (t, m t) (0,1) = 0) ∧
      let M := -3*z^2*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        + 2*deriv (leadingGap rho) 1/z^3
      HasDerivAt m (-M / (2*(anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1)
        +12*leadingGap rho 1/z^5)) 0 ∧
      ∃ ε > 0, ∀ᶠ t in 𝓝 0, ∀ r ∈ Ioo (z-ε) (z+ε), r ≠ m t → S (t, m t) < S (t,r)

private theorem stationary_zero_rejected : ¬ stationaryArena.Law zeroBoundary := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨_, z, hz, _, _, hBal, _⟩ := quartic_depth_infima hRoot
  obtain ⟨m, _, _, _, _, ε, hε, hMin⟩ := law hRoot hz hBal
  obtain ⟨t, ht⟩ := hMin.exists
  have hzmem : z ∈ Ioo (z-ε) (z+ε) := ⟨by linarith, by linarith⟩
  have hplus : z+ε/2 ∈ Ioo (z-ε) (z+ε) := ⟨by linarith, by linarith⟩
  by_cases he : z = m t
  · have hn : z+ε/2 ≠ m t := by
      rw [← he]
      linarith
    exact (lt_irrefl (0 : ℝ)) (ht (z+ε/2) hplus hn)
  · exact (lt_irrefl (0 : ℝ)) (ht z hzmem he)

private theorem boundaryDependence : ObservationalDependence boundarySignature actualBoundary := by
  intro i
  cases i
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨_, z, hz, _, _, hBal, _⟩ := quartic_depth_infima hRoot
  obtain ⟨m, _, _, _, _, ε, hε, hMin⟩ := radial_stationary_branch hRoot hz hBal
  obtain ⟨t, ht⟩ := hMin.exists
  have hzmem : z ∈ Ioo (z-ε) (z+ε) := ⟨by linarith, by linarith⟩
  have hplus : z+ε/2 ∈ Ioo (z-ε) (z+ε) := ⟨by linarith, by linarith⟩
  by_cases he : z = m t
  · have hn : z+ε/2 ≠ m t := by
      rw [← he]
      linarith
    exact ⟨(), (rho,(t,m t)), (rho,(t,z+ε/2)), ne_of_lt (ht (z+ε/2) hplus hn)⟩
  · exact ⟨(), (rho,(t,m t)), (rho,(t,z)), ne_of_lt (ht z hzmem he)⟩

noncomputable def radialStationaryFamily :
    Registration stationaryArena (type_of% @radial_stationary_branch) where
  actual := actualBoundary
  bridge := Iff.rfl
  variation := ⟨@radial_stationary_branch, zeroBoundary, stationary_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity stationaryArena.Law
    actualBoundary zeroBoundary stationary_zero_rejected
  dependence := boundaryDependence

set_option linter.style.longLine false in
noncomputable def radialStationaryAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radial_stationary_branch) (Realization boundarySignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima.radial_stationary_branch.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima.radialStationaryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨stationaryArena⟩
  objectArena := .source ⟨stationaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source stationaryArena ⟨radialStationaryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundarySignature actualBoundary.readout actualBoundary.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
