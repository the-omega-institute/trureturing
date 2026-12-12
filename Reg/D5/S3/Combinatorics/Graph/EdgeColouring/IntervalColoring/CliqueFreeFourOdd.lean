import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the greatest K₅-free interval-coloring span at odd order. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd

open _root_.IntervalColoring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private abbrev targetSignature : Signature :=
  signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def targetActual : Realization targetSignature :=
  realize targetSignature (fun _ _ n => (3 * n - 5) / 2) (fun e => nomatch e)

private def targetIntervention : Realization targetSignature :=
  realize targetSignature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev greatestArena : Arena where
  signature := targetSignature
  Law R := ∀ {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n),
    IsGreatest {w | ∃ G : Coloring n w, G.toSimpleGraph.CliqueFree 5} (R.readout () () n)

private theorem intervention_fails : ¬ greatestArena.Law targetIntervention := by
  intro h
  have hodd : Odd (3 : ℕ) := ⟨1, by decide⟩
  have actualGreatest := isGreatest_cliqueFree_of_odd (n := 3) (by decide) hodd
  have intervenedGreatest := @h 3 (by decide) hodd
  have hbound : (3 : ℕ) ≤ 2 := actualGreatest.2 intervenedGreatest.1
  exact (by decide : ¬ (3 : ℕ) ≤ 2) hbound

def greatestEvidence :
    Registration greatestArena (type_of% @IntervalColoring.isGreatest_cliqueFree_of_odd) where
  actual := targetActual
  bridge := Iff.rfl
  variation := ⟨@IntervalColoring.isGreatest_cliqueFree_of_odd, targetIntervention,
    intervention_fails⟩
  sensitivity := sensitivity greatestArena.Law targetActual targetIntervention intervention_fails
  dependence := by
    intro i
    refine ⟨(), 3, 5, ?_⟩
    change (2 : ℕ) ≠ 5
    decide

def isGreatest_cliqueFree_of_oddBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IntervalColoring.isGreatest_cliqueFree_of_odd) (Realization targetSignature) Unit Unit where
  unitName := `IntervalColoring.isGreatest_cliqueFree_of_odd.__information_unit
  realizationName := ``greatestEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨greatestArena⟩
  objectArena := .source ⟨greatestArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source greatestArena ⟨greatestEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize targetSignature (fun _ _ n => (3 * n - 5) / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
