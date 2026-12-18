import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowWitness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric

/-! The distance-bound observation for the first pair of witness rows. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowWitness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.IntegralU5

open GroupAndMetric (distanceObs distanceActual distanceFalse distanceDepends)

namespace three_row_witness_pairwise_dist_le_six

private abbrev arena : Arena where
  signature := distanceObs
  Law R := R.readout () () 6 A B ∧ WordDistLe 6 A C ∧ WordDistLe 6 B C

private theorem rejected : ¬ arena.Law distanceFalse := fun h => h.1

def source : Registration arena (type_of% @IntegralU5.three_row_witness_pairwise_dist_le_six) where
  actual := distanceActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.three_row_witness_pairwise_dist_le_six, distanceFalse, rejected⟩
  sensitivity := sensitivity arena.Law distanceActual distanceFalse rejected
  dependence := distanceDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.three_row_witness_pairwise_dist_le_six) (Realization distanceObs) Unit Unit where
  unitName := `IntegralU5.three_row_witness_pairwise_dist_le_six.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowWitness.three_row_witness_pairwise_dist_le_six.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize distanceObs distanceActual.readout distanceActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end three_row_witness_pairwise_dist_le_six

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowWitness
