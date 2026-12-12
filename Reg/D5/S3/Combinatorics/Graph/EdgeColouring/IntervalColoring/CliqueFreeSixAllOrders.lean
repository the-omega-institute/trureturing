import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixAllOrders
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the greatest K₇-free interval-coloring span at every order at least two. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixAllOrders

open _root_.IntervalColoring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private abbrev targetSignature : Signature :=
  signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def targetActual : Realization targetSignature :=
  realize targetSignature
    (fun _ _ n => if n = 2 then 1 else if n = 4 then 4 else (5 * n - 9) / 3)
    (fun e => nomatch e)

private def targetIntervention : Realization targetSignature :=
  realize targetSignature (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev greatestArena : Arena where
  signature := targetSignature
  Law R := ∀ {n : ℕ} (hn : 2 ≤ n),
    IsGreatest {w | ∃ G : Coloring n w, G.toSimpleGraph.CliqueFree 7} (R.readout () () n)

private theorem intervention_fails : ¬ greatestArena.Law targetIntervention := by
  intro h
  have actualGreatest := isGreatest_cliqueFree_seven_all_orders (n := 2) (by decide)
  have intervenedGreatest := @h 2 (by decide)
  have hbound : (4 : ℕ) ≤ 1 := actualGreatest.2 intervenedGreatest.1
  exact (by decide : ¬ (4 : ℕ) ≤ 1) hbound

def greatestEvidence :
    Registration greatestArena
      (type_of% @IntervalColoring.isGreatest_cliqueFree_seven_all_orders) where
  actual := targetActual
  bridge := Iff.rfl
  variation := ⟨@IntervalColoring.isGreatest_cliqueFree_seven_all_orders,
    targetIntervention, intervention_fails⟩
  sensitivity := sensitivity greatestArena.Law targetActual targetIntervention intervention_fails
  dependence := by
    intro i
    refine ⟨(), 2, 4, ?_⟩
    change (1 : ℕ) ≠ 4
    decide

def isGreatest_cliqueFree_seven_all_ordersBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IntervalColoring.isGreatest_cliqueFree_seven_all_orders)
      (Realization targetSignature) Unit Unit where
  unitName := `IntervalColoring.isGreatest_cliqueFree_seven_all_orders.__information_unit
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
  readout := some (realize targetSignature
    (fun _ _ n => if n = 2 then 1 else if n = 4 then 4 else (5 * n - 9) / 3)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixAllOrders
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

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeSixAllOrders
