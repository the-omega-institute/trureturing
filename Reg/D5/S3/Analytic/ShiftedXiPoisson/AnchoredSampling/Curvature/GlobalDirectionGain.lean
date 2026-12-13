import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the directional gain between the two depth infima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain

open private signature actual zeroReadout dependence from
  Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30 * rho ^ 2 - 33 * rho + 36) / (1 - rho)
    let D := rho * (76 - 106 * rho + 72 * rho ^ 2) / (4 * (1 - rho) ^ 2)
    let F := centeredProfile A (leadingGap rho 1) D 0
    let P := sInf (F '' Ioi 0)
    let mean : ℝ × ℝ := (Real.sqrt 2 / 2, Real.sqrt 2 / 2)
    let gap : ℝ × ℝ := (-(Real.sqrt 2 / 2), Real.sqrt 2 / 2)
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho, t ^ 5, p.1, p.2)
    let I (t : ℝ) := sInf (H t '' cappedUnitDirections)
    let IAnti (t : ℝ) := sInf ((fun x => H t (x, gap)) '' depthTriangle 1)
    let G := H 0 ((1, 1), mean) - H 0 ((1, 1), gap)
    0 < G ∧ ∃ z > 0, F z = P ∧
      let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
      K < 0 ∧ Tendsto (fun t => (IAnti t - I t) / t ^ 4) (𝓝[>] 0) (𝓝 (K ^ 2 / G))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hGain := (law hRoot).1
  change (0 : ℝ) < 0 - 0 at hGain
  simp at hGain

noncomputable def directionalGainFamily :
    Registration arena (type_of% @global_directional_gain) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@global_directional_gain, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def directionalGainAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@global_directional_gain) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain.global_directional_gain.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain.directionalGainFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨directionalGainFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
