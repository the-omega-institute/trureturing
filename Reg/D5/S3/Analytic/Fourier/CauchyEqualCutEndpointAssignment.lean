import D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The rank-dependent readout of the closed exponent in the attainment equality. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment

open _root_.D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => apertureExponent n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ n => apertureExponent n + 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law family := ∀ n : ℕ,
    (∀ (channels rows cols : Fin n → ℕ),
      StrictMono channels → StrictMono rows → StrictMono cols →
      apertureExponent n + offsetExcess rows cols + 2 * levelExcess channels ≤
          assignmentCost channels rows cols Fin.revPerm Fin.revPerm ∧
        ∀ rowPerm colPerm : Equiv.Perm (Fin n),
          assignmentCost channels rows cols Fin.revPerm Fin.revPerm ≤
            assignmentCost channels rows cols rowPerm colPerm) ∧
    assignmentCost (n := n) Fin.val Fin.val Fin.val Fin.revPerm Fin.revPerm =
      family.readout () () n

private theorem source_equivalence :
    (type_of% endpoint_assignment_minimum) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hzero : (0 : ℕ) = 1 := (h 0).2
  exact Nat.zero_ne_one hzero

def family : Registration arena (type_of% endpoint_assignment_minimum) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp endpoint_assignment_minimum, rejected, rejected_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro _
    refine ⟨(), (0 : ℕ), (2 : ℕ), ?_⟩
    change apertureExponent 0 ≠ apertureExponent 2
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    endpoint_assignment_minimum (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment.endpoint_assignment_minimum
    "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyEqualCutEndpointAssignment
