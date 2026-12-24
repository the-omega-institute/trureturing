import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the exact restricted minimum at small positive scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment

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
    let H (t : ℝ) (x : ℝ × ℝ) := readH (rho, t^5, x, gapDirection)
    ∃ z > 0, F z = P ∧ ∃ m : ℝ → ℝ,
      m 0 = z ∧ ContDiffAt ℝ 2 m 0 ∧
      (∀ᶠ t in 𝓝 0, fderiv ℝ (boundaryProfile rho) (t, m t) (0, 1) = 0) ∧
      let M := -3*z^2*(deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        + 2*deriv (leadingGap rho) 1/z^3
      HasDerivAt m (-M / (2*(A+D)+12*b/z^5)) 0 ∧
      ∀ᶠ t in 𝓝[>] 0, let x := depths (t, m t, m t)
      x ∈ depthTriangle 1 ∧ H t x = sInf (H t '' depthTriangle 1) ∧
        ∀ v ∈ depthTriangle 1, v ≠ x → H t x < H t v

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨z, hz, hMin, m, hm0, hm, hmStationary, hmDeriv, hAttains⟩ := law hRoot
  obtain ⟨t, ht⟩ := hAttains.exists
  let x := depths (t, m t, m t)
  let u : ℝ × ℝ := (1/2, 1)
  let v : ℝ × ℝ := (1/4, 1)
  have hu : u ∈ depthTriangle 1 := ⟨by norm_num [u], by norm_num [u], le_rfl⟩
  have hv : v ∈ depthTriangle 1 := ⟨by norm_num [v], by norm_num [v], le_rfl⟩
  have huv : u ≠ v := by
    intro heq
    have h := congrArg Prod.fst heq
    norm_num [u,v] at h
  by_cases hx : u = x
  · have h := ht.2.2 v hv (fun heq => huv (hx.trans heq.symm))
    exact (lt_irrefl (0 : ℝ)) h
  · have h := ht.2.2 u hu hx
    exact (lt_irrefl (0 : ℝ)) h

noncomputable def restrictedAttainmentFamily :
    Registration arena (type_of% @restricted_depth_attainment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@restricted_depth_attainment, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def restrictedAttainmentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@restricted_depth_attainment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment.restricted_depth_attainment.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment.restrictedAttainmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨restrictedAttainmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment
