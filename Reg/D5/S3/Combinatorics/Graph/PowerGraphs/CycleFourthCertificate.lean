import D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A source-bound audit of the closed-walk budget exclusion. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate

open _root_.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev walkSignature : Signature :=
  signature Word (fun _ => List Bool) (fun _ => Nat)

private def walkActual : Realization walkSignature :=
  realize walkSignature (fun _ s bs => (run (start s) bs).cost) (fun e => nomatch e)

private def walkIntervention : Realization walkSignature :=
  realize walkSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev walkArena : Arena where
  signature := walkSignature
  Law R := ∀ (s : Word) (bs : List Bool),
    (run (start s) bs).word = s → 11 ≤ (run (start s) bs).len →
    5 ≤ (run (start s) bs).zeros → 5 ≤ (run (start s) bs).ones →
    2 ≤ (run (start s) bs).rises → ¬ R.readout () s bs ≤ 10

private theorem walk_intervention_fails : ¬ walkArena.Law walkIntervention := by
  intro h
  let bs := [false, false, true, true, false, true, true, false, false, false, true]
  exact h 1 bs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def walkEvidence : Registration walkArena (type_of% (@closedWalk_not_cost_le_ten)) where
  actual := walkActual
  bridge := Iff.rfl
  variation := ⟨closedWalk_not_cost_le_ten, walkIntervention, walk_intervention_fails⟩
  sensitivity := sensitivity walkArena.Law walkActual walkIntervention walk_intervention_fails
  dependence := by
    intro role
    cases role
    exact ⟨0, [], [true], by decide⟩

def walkRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@closedWalk_not_cost_le_ten) (Realization walkSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate.closedWalk_not_cost_le_ten.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate.walkEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨walkArena⟩
  objectArena := .source ⟨walkArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source walkArena ⟨walkEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize walkSignature (fun _ s bs => (run (start s) bs).cost) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
