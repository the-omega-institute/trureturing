import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints
import Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation

/-! Source-bound readouts for the Bell-diagonal CHSH endpoint limits. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open Filter
open scoped Topology
open _root_.Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev quarticArena : Arena where
  signature := violationSignature
  Law R := Tendsto (fun c => R.readout () () c / c^4) (𝓝[>] (0 : ℝ)) (𝓝 (3/4))

private theorem zero_quartic_limit : ¬ quarticArena.Law zeroViolation := by
  intro h
  have hzero : Tendsto (fun c : ℝ => zeroViolation.readout () () c / c^4)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zeroViolation] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
  have heq := tendsto_nhds_unique h hzero
  norm_num at heq

def quarticSource : Registration quarticArena (type_of% violation_quartic_limit) where
  actual := actualViolation
  bridge := Iff.rfl
  variation := ⟨violation_quartic_limit, zeroViolation, zero_quartic_limit⟩
  sensitivity := sensitivity quarticArena.Law actualViolation zeroViolation zero_quartic_limit
  dependence := violationDependence

def quarticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@violation_quartic_limit) (Realization violationSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints.quarticUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints.quarticSource
  realizationSource := none
  generated := false
  arena := .source ⟨quarticArena⟩
  objectArena := .source ⟨quarticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarticArena ⟨quarticSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize violationSignature (fun _ _ c => violation c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def oneViolation : Realization violationSignature :=
  realize violationSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev saturationArena : Arena where
  signature := violationSignature
  Law R := Tendsto (fun c => (1 - R.readout () () c) / (critical-c)^2)
    (𝓝[<] critical) (𝓝 (16/(1-critical)^2))

private theorem one_saturation_limit : ¬ saturationArena.Law oneViolation := by
  intro h
  have hzero : Tendsto (fun c : ℝ => (1 - oneViolation.readout () () c) / (critical-c)^2)
      (𝓝[<] critical) (𝓝 0) := by
    simpa [oneViolation] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] critical) (𝓝 0))
  have hpos : 0 < 16 / (1-critical)^2 :=
    div_pos (by norm_num) (pow_pos (sub_pos.mpr critical_mem.2) _)
  exact hpos.ne' (tendsto_nhds_unique h hzero)

def saturationSource : Registration saturationArena (type_of% violation_saturation_limit) where
  actual := actualViolation
  bridge := Iff.rfl
  variation := ⟨violation_saturation_limit, oneViolation, one_saturation_limit⟩
  sensitivity := sensitivity saturationArena.Law actualViolation oneViolation one_saturation_limit
  dependence := violationDependence

def saturationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@violation_saturation_limit) (Realization violationSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints.saturationUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints.saturationSource
  realizationSource := none
  generated := false
  arena := .source ⟨saturationArena⟩
  objectArena := .source ⟨saturationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source saturationArena ⟨saturationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize violationSignature (fun _ _ c => violation c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Endpoints
