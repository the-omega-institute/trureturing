import D5.S3.Combinatorics.Graph.Betweenness.MostafaMinimumOrder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Connectivity of the native attainment graph. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaMinimumOrder

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph MostafaPerfectReversal _root_.MostafaMinimumOrder

noncomputable section

private abbrev graphSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => SimpleGraph (Fin 8)) (fun _ => Bool)

private noncomputable def actual : Realization graphSignature :=
  realize graphSignature (fun _ _ G => @decide G.Connected (Classical.propDecidable _))
    (fun e => nomatch e)

private def never : Realization graphSignature :=
  realize graphSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := graphSignature
  Law R := R.readout () () attainmentGraph = true ∧ Reverses attainmentGraph

private theorem neverFails : ¬ arena.Law never := by
  intro h
  have hbad : false = true := h.1
  cases hbad

private theorem dependence : ObservationalDependence graphSignature actual := by
  intro i
  refine ⟨(), attainmentGraph, ⊥, ?_⟩
  intro h
  change @decide attainmentGraph.Connected (Classical.propDecidable _) =
    @decide (⊥ : SimpleGraph (Fin 8)).Connected (Classical.propDecidable _) at h
  have htrue := @decide_eq_true _ (Classical.propDecidable _)
    attainment_graph_connected_reverses.1
  exact SimpleGraph.not_connected_bot
    (@of_decide_eq_true _ (Classical.propDecidable _) (h.symm.trans htrue))

def family : Registration arena (type_of% @attainment_graph_connected_reverses) where
  actual := actual
  bridge := by
    change (attainmentGraph.Connected ∧ Reverses attainmentGraph) ↔
      (@decide attainmentGraph.Connected (Classical.propDecidable _) = true ∧
        Reverses attainmentGraph)
    constructor
    · exact fun h =>
        ⟨@decide_eq_true _ (Classical.propDecidable _) h.1, h.2⟩
    · exact fun h =>
        ⟨@of_decide_eq_true _ (Classical.propDecidable _) h.1, h.2⟩
  variation := ⟨⟨@decide_eq_true _ (Classical.propDecidable _)
      attainment_graph_connected_reverses.1, attainment_graph_connected_reverses.2⟩,
      never, neverFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual never neverFails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@MostafaMinimumOrder.attainment_graph_connected_reverses)
    (Realization graphSignature) Unit Unit where
  unitName := `MostafaMinimumOrder.attainment_graph_connected_reverses.__information_unit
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
  readout := some (realize graphSignature
    (fun _ _ G => @decide G.Connected (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.MostafaMinimumOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end

end Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaMinimumOrder
