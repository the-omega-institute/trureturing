import D5.S0.Computability.DescriptionComplexity.ControllerDescription
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Exact source binding for the cardinality observation of the description capacity theorem. -/

namespace Reg.D5.S0.Computability.DescriptionComplexity.ControllerDescription

open _root_.D5.S0.Computability.DescriptionComplexity.ControllerDescription
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev Parameters := Σ _ : Nat, Nat

private abbrev reading : Signature :=
  signature Parameters (fun _ => Nat) (fun _ => Nat)

private def actual : Realization reading :=
  realize reading (fun _ p choices => choices ^ p.1) (fun e => nomatch e)

private def collapsed : Realization reading :=
  realize reading (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∀ keys choices width : Nat,
    Nonempty (Description keys choices width) ↔
      O.readout () ⟨keys, width⟩ choices ≤ 2 ^ width

private theorem collapsed_fails : ¬ arena.Law collapsed := by
  intro law
  have described := (law 1 2 0).mpr (by decide)
  have bound := (prefix_description_capacity 1 2 0).mp described
  exact (by decide : ¬ 2 ^ 1 ≤ 2 ^ (0 : Nat)) bound

private theorem depends : ObservationalDependence reading actual := by
  intro role
  cases role
  exact ⟨⟨1, 0⟩, 1, 2, by decide⟩

def family : Registration arena (type_of% @prefix_description_capacity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prefix_description_capacity, collapsed, collapsed_fails⟩
  sensitivity := sensitivity arena.Law actual collapsed collapsed_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prefix_description_capacity) (Realization reading) Unit Unit where
  unitName :=
    (Lean.Name.str `D5.S0.Computability.DescriptionComplexity.ControllerDescription
      "prefix_description_capacity").str "audit"
  realizationName := `Reg.D5.S0.Computability.DescriptionComplexity.ControllerDescription.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ p choices => choices ^ p.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.DescriptionComplexity.ControllerDescription
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Computability.DescriptionComplexity.ControllerDescription
