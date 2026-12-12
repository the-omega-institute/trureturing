import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixOrderThree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the greatest K₇-free interval-coloring span at order `3 * g`. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixOrderThree

open _root_.IntervalColoring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private abbrev targetSignature : Signature :=
  signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def targetActual : Realization targetSignature :=
  realize targetSignature (fun _ _ g => 5 * g - 3) (fun e => nomatch e)

private def targetIntervention : Realization targetSignature :=
  realize targetSignature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev greatestArena : Arena where
  signature := targetSignature
  Law R := ∀ {g : ℕ} (hg : 1 ≤ g),
    IsGreatest {w | ∃ G : Coloring (3 * g) w, G.toSimpleGraph.CliqueFree 7} (R.readout () () g)

private theorem intervention_fails : ¬ greatestArena.Law targetIntervention := by
  intro h
  have actualGreatest := isGreatest_cliqueFree_seven_of_three_mul (g := 1) (by decide)
  have intervenedGreatest := @h 1 (by decide)
  have hbound : (3 : ℕ) ≤ 2 := actualGreatest.2 intervenedGreatest.1
  exact (by decide : ¬ (3 : ℕ) ≤ 2) hbound

def greatestEvidence :
    Registration greatestArena
      (type_of% @IntervalColoring.isGreatest_cliqueFree_seven_of_three_mul) where
  actual := targetActual
  bridge := Iff.rfl
  variation := ⟨@IntervalColoring.isGreatest_cliqueFree_seven_of_three_mul, targetIntervention,
    intervention_fails⟩
  sensitivity := sensitivity greatestArena.Law targetActual targetIntervention intervention_fails
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    change (2 : ℕ) ≠ 7
    decide

def isGreatest_cliqueFree_seven_of_three_mulBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IntervalColoring.isGreatest_cliqueFree_seven_of_three_mul)
      (Realization targetSignature) Unit Unit where
  unitName := `IntervalColoring.isGreatest_cliqueFree_seven_of_three_mul.__information_unit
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
  readout := some (realize targetSignature (fun _ _ g => 5 * g - 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixOrderThree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixOrderThree
