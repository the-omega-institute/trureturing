import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation

/-! Source-bound readouts for the Bell-diagonal CHSH violation probability. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open Set

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev violationSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actualViolation : Realization violationSignature :=
  realize violationSignature (fun _ _ c => violation c) (fun e => nomatch e)

def zeroViolation : Realization violationSignature :=
  realize violationSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem halfCritical_mem : critical / 2 ∈ Ioc (0 : ℝ) critical :=
  ⟨by linarith [critical_mem.1], by linarith [critical_mem.1]⟩

theorem violationDependence : ObservationalDependence violationSignature actualViolation := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), critical/2, critical, ?_⟩
  exact (violation_strictMono halfCritical_mem ⟨critical_mem.1, le_rfl⟩
    (by linarith [critical_mem.1])).ne

abbrev strictArena : Arena where
  signature := violationSignature
  Law R := StrictMonoOn (fun c => R.readout () () c) (Ioc 0 critical)

private theorem zero_not_strict : ¬ strictArena.Law zeroViolation := by
  intro h
  have hh := h halfCritical_mem ⟨critical_mem.1, le_rfl⟩ (by linarith [critical_mem.1])
  exact (lt_irrefl (0 : ℝ)) hh

def strictSource : Registration strictArena (type_of% violation_strictMono) where
  actual := actualViolation
  bridge := Iff.rfl
  variation := ⟨violation_strictMono, zeroViolation, zero_not_strict⟩
  sensitivity := sensitivity strictArena.Law actualViolation zeroViolation zero_not_strict
  dependence := violationDependence

def strictAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@violation_strictMono) (Realization violationSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation.strictUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation.strictSource
  realizationSource := none
  generated := false
  arena := .source ⟨strictArena⟩
  objectArena := .source ⟨strictArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source strictArena ⟨strictSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize violationSignature (fun _ _ c => violation c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def shiftedViolation : Realization violationSignature :=
  realize violationSignature (fun _ _ c => violation c + 1) (fun e => nomatch e)

abbrev halfArena : Arena where
  signature := violationSignature
  Law R := R.readout () () (1/2) = 21/5 - 24 * Real.arctan (1/7)

private theorem shifted_fails : ¬ halfArena.Law shiftedViolation := by
  intro h
  change violation (1/2) + 1 = _ at h
  linarith [violation_half]

def halfSource : Registration halfArena (type_of% violation_half) where
  actual := actualViolation
  bridge := Iff.rfl
  variation := ⟨violation_half, shiftedViolation, shifted_fails⟩
  sensitivity := sensitivity halfArena.Law actualViolation shiftedViolation shifted_fails
  dependence := violationDependence

def halfAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@violation_half) (Realization violationSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation.halfUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation.halfSource
  realizationSource := none
  generated := false
  arena := .source ⟨halfArena⟩
  objectArena := .source ⟨halfArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source halfArena ⟨halfSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize violationSignature (fun _ _ c => violation c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation
