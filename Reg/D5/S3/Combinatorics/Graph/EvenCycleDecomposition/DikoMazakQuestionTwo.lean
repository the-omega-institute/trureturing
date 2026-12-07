import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionTwo
import Reg.Support.SingleDependentReadout

/-! Observing the normalized endpoint pair in the witness adjacency law. -/

namespace Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionTwo

open _root_.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.CycleColoring
open _root_.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionTwo
open _root_.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion.Topology
  (edgeSet mem_edgeSet)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature (Fin 138) (fun _ => Fin 138)
    (fun _ => Edge 138)

def actual : Realization signature :=
  realize signature (fun _ u v => orderedEdge u v) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ u _ => (u, u)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ u v : Fin 138, graph.Adj u v ↔ R.readout () u v ∈ edgeSet

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h01 : graph.Adj 0 1 := (graph_adj_iff 0 1).mpr ((mem_edgeSet _).mpr (by decide))
  have hdiag : (0, 0) ∈ edgeSet := (h 0 1).mp h01
  exact (graph.ne_of_adj ((graph_adj_iff 0 0).mpr hdiag)) rfl

def family : Registration arena (type_of% (@graph_adj_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨graph_adj_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    rintro ⟨⟩
    exact ⟨0, 0, 1, by change orderedEdge (0 : Fin 138) 0 ≠ orderedEdge 0 1; decide⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@graph_adj_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionTwo.graph_adj_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionTwo.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ u v => orderedEdge u v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionTwo
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionTwo
