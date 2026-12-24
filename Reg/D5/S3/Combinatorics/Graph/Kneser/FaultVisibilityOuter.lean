import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityOuter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The source readout is the greatest outer cardinality as the residual budget varies. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityOuter

open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

namespace maximum

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℕ) (fun _ => ℕ) (fun _ => ℕ)

def observe : (i : Unit) → (p : signature.Params) → signature.State p → signature.Output i p :=
  fun _ n r => outerValue n r

def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n r : ℕ}, 7 ≤ n → 2 * r + 3 ≤ n →
    IsGreatest {s : ℕ | ∃ X : Finset (Edge n),
      s = X.card ∧ OuterShortest X (commonNeighborCount n - 1 - r)} (R.readout () n r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h (n := 7) (r := 0) (by decide) (by decide)
  have h6 := outer_source_exact (n := 7) (r := 0) (by decide) (by decide)
  have he := h0.unique h6
  change 0 = 6 at he
  exact (by decide : ¬ (0 : ℕ) = 6) he

def family : Registration arena (type_of% (@outer_source_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_source_exact, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    exact ⟨9, 0, 3, by change outerValue 9 0 ≠ outerValue 9 3; decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_source_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``outer_source_exact "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityOuter
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end maximum

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityOuter
