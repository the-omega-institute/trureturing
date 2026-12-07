import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Witness23

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Witness23
open _root_.IntervalColoring _root_.IntervalOrder23
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature where
  Params := Unit
  State _ := List WitnessEdge
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization sig :=
  realize sig (fun _ _ data => certificateAccepted 23 38 232 data lowerEndpoint)
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := R.readout () () edges = true

private theorem rejected_law : ¬ arena.Law rejected := by decide

private theorem empty_rejected : certificateAccepted 23 38 232 [] lowerEndpoint = false := by decide

def evidence : Registration arena (type_of% certificateAccepted_edges) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨certificateAccepted_edges, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), edges, [], ?_⟩
    change certificateAccepted 23 38 232 edges lowerEndpoint ≠
      certificateAccepted 23 38 232 [] lowerEndpoint
    rw [certificateAccepted_edges, empty_rejected]
    decide

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@certificateAccepted_edges) (Realization sig) Unit Unit where
  unitName := `IntervalOrder23.certificateAccepted_edges.__information_unit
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
  readout := some (realize sig
    (fun _ _ data => certificateAccepted 23 38 232 data lowerEndpoint) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Witness23
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Witness23
