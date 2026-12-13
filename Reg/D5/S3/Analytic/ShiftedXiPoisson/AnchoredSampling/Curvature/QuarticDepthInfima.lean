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
    ∃ z > 0, F z = P ∧
      let L := -z^3 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        - deriv (leadingGap rho) 1 / z^2
      let K := -2*D*z^2
      let S := boundaryProfile rho
      let Q := (fderiv ℝ ((fun p => fderiv ℝ S p (1, 0))) (0, z) (1, 0) -
        (fderiv ℝ ((fun p => fderiv ℝ S p (0, 1))) (0, z) (1, 0))^2 /
          (2*(A+D)+12*b/z^5))/2
      Tendsto (fun t => (IAnti t - diagonalCurvature rho 1 - t^2*P - t^3*L)/t^4)
        (𝓝[>] 0) (𝓝 Q) ∧
      Tendsto (fun t => (I t - diagonalCurvature rho 1 - t^2*P - t^3*L)/t^4)
        (𝓝[>] 0) (𝓝 (Q-K^2/G))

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
  obtain ⟨Q, hZero⟩ : ∃ Q : ℝ,
      Tendsto (fun t : ℝ => (0 - d - t^2 * P - t^3 * L)/t^4) (𝓝[>] 0) (𝓝 Q) := by
    have hImage : ((fun _ : ℝ × ℝ => (0 : ℝ)) '' depthTriangle 1) = {0} := by
      ext k
      simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨(1/2, 1), ⟨by norm_num, by norm_num, le_rfl⟩, rfl⟩
    change Tendsto (fun t : ℝ =>
      (sInf ((fun _ : ℝ × ℝ => (0 : ℝ)) '' depthTriangle 1) - d - t^2 * P - t^3 * L)/t^4) _ _ at hLim
    rw [hImage, csInf_singleton] at hLim
    exact ⟨_, hLim⟩
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hNum : Tendsto (fun t : ℝ => 0 - d - t^2 * P - t^3 * L) (𝓝[>] 0) (𝓝 0) := by
    have h := hZero.mul (hT.pow 4)
    rw [zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt (show 0 < t from ht)))
  have hAt : Tendsto (fun t : ℝ => 0 - d - t^2 * P - t^3 * L) (𝓝[>] 0) (𝓝 (-d)) := by
    have h := ((tendsto_const_nhds (x := (0 : ℝ) - d)).sub ((hT.pow 2).mul_const P)).sub
      ((hT.pow 3).mul_const L)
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima
