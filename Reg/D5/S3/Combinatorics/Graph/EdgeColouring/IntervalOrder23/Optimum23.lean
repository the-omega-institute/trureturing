import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Optimum23

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Optimum23

open _root_.IntervalColoring _root_.IntervalOrder23
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature where
  Params := Unit
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig := realize sig (fun _ _ s => s) (fun e => nomatch e)

private def rejected : Realization sig := realize sig (fun _ _ _ => 39) (fun e => nomatch e)

private theorem depends : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 38, 39, ?_⟩
  change (38 : Nat) ≠ 39
  decide

private def Optimum : Arena where
  signature := sig
  Law R := IsGreatest {s : Nat | Nonempty (Coloring 23 (R.readout () () s))} 38

private theorem optimumBad : ¬ Optimum.Law rejected := by
  intro h
  exact h.1.elim noColoring39.false

def optimumEvidence : Registration Optimum (type_of% @exactOptimum23) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exactOptimum23, rejected, optimumBad⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hn => (hn (@Subsingleton.elim Unit inferInstance j i)).elim, rfl, optimumBad⟩
    · intro i
      exact nomatch i
  dependence := depends

def exactOptimum23Binding : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntervalOrder23.exactOptimum23) (Realization sig) Unit Unit where
  unitName := `IntervalOrder23.exactOptimum23.__information_unit
  realizationName := ``optimumEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨Optimum⟩
  objectArena := .source ⟨Optimum⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Optimum ⟨optimumEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Optimum23
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Span
private abbrev sig : Signature where
  Params := Unit
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig := realize sig (fun _ _ s => s) (fun e => nomatch e)
private def bad : Realization sig := realize sig (fun _ _ _ => 39) (fun e => nomatch e)
private def arena : Arena where
  signature := sig
  Law R := ∀ {s : Nat} (_ : Coloring 23 s), R.readout () () s ≤ 38
private theorem badLaw : ¬ arena.Law bad := by
  intro h
  have contra := @h 38 witness38
  change 39 ≤ 38 at contra
  exact (by decide : ¬ 39 ≤ 38) contra
private theorem depends : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 38, 39, ?_⟩
  change (38 : Nat) ≠ 39
  decide
def evidence : Registration arena (type_of% @span_le38) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@span_le38, bad, badLaw⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨bad, fun j hn => (hn (@Subsingleton.elim Unit inferInstance j i)).elim, rfl, badLaw⟩
    · intro i
      exact nomatch i
  dependence := depends

def span_le38Binding : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntervalOrder23.span_le38) (Realization sig) Unit Unit where
  unitName := `IntervalOrder23.span_le38.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Optimum23
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Span

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Optimum23
