import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for joint depth and direction attainment at small positive scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open ProfileHalfGap
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection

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
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) := readH (rho, t ^ 5, p.1, p.2)
    let Hgap (t : ℝ) (x : ℝ × ℝ) := readH (rho, t ^ 5, x, gapDirection)
    let G := readH (rho, 0, (1, 1), meanDirection) - readH (rho, 0, (1, 1), gapDirection)
    0 < G ∧ ∃ z > 0, F z = sInf (F '' Ioi 0) ∧ 2 * (A + D) * z ^ 5 = 3 * b ∧
      let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
      let M := -3 * z ^ 2 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        + 2 * deriv (leadingGap rho) 1 / z ^ 3
      let F₂ := 2 * (A + D) + 12 * b / z ^ 5
      0 < F₂ ∧ ∃ yJoint yGap a g : ℝ → ℝ,
        yJoint 0 = z ∧ yGap 0 = z ∧ ContDiffAt ℝ 2 yJoint 0 ∧ ContDiffAt ℝ 2 yGap 0 ∧
        HasDerivAt yJoint (-M / F₂) 0 ∧ HasDerivAt yGap (-M / F₂) 0 ∧
        Tendsto (fun t => a t / t ^ 2) (𝓝[>] 0) (𝓝 (-K / G)) ∧
        Tendsto (fun t => (yJoint t - yGap t) / t ^ 2) (𝓝[>] 0) (𝓝 (4 * K ^ 2 / (z * G * F₂))) ∧
        (∀ᶠ t in 𝓝[>] 0, let x := depths (t, yJoint t, yJoint t)
          let d := a t • meanDirection + g t • gapDirection
          0 < g t ∧ (x, d) ∈ cappedUnitDirections ∧ H t (x, d) = sInf (H t '' cappedUnitDirections) ∧
          ∀ p ∈ cappedUnitDirections, H t p = sInf (H t '' cappedUnitDirections) ↔
            p.1 = x ∧ (p.2 = d ∨ p.2 = -d)) ∧
        ∀ᶠ t in 𝓝[>] 0, let x := depths (t, yGap t, yGap t)
          x ∈ depthTriangle 1 ∧ Hgap t x = sInf (Hgap t '' depthTriangle 1) ∧
            ∀ v ∈ depthTriangle 1, v ≠ x → Hgap t x < Hgap t v

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨_, z, hz, hMin, hBalance, hF₂, y, v, a, g, hy0, hv0, hy, hv, hy', hv', hA, hMove, hJoint, hGap⟩ :=
    law hRoot
  obtain ⟨t, ht⟩ := hJoint.exists
  let u : ℝ × ℝ := (1 / 2, 1)
  let w : ℝ × ℝ := (1 / 4, 1)
  have hu : (u, gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hw : (w, gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [w], by norm_num [w], le_rfl⟩, gap_direction_unit⟩
  have huEq := (ht.2.2.2 (u, gapDirection) hu).mp (by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    exact ht.2.2.1)
  have hwEq := (ht.2.2.2 (w, gapDirection) hw).mp (by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    exact ht.2.2.1)
  have h := congrArg Prod.fst (huEq.1.trans hwEq.1.symm)
  norm_num [u, w] at h

noncomputable def jointAttainmentFamily :
    Registration arena (type_of% @joint_depth_direction_attainment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@joint_depth_direction_attainment, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def jointAttainmentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@joint_depth_direction_attainment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection.joint_depth_direction_attainment.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection.jointAttainmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨jointAttainmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection
