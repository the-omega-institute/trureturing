import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowObstruction
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.TwoRowFit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates

/-! The third product observation in the obstruction to a common right fit. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowObstruction

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.IntegralU5

open Coordinates (productObs productActual productOne productDepends)

namespace three_row_witness_no_length_three_fit

private abbrev arena : Arena where
  signature := productObs
  Law R := ¬ ∃ Z : U5,
    HasWordLenLe 3 (A * Z) ∧ HasWordLenLe 3 (B * Z) ∧ HasWordLenLe 3 (R.readout () () C Z)

private theorem rejected : ¬ arena.Law productOne := by
  intro h
  obtain ⟨Z, ha, hb⟩ := IntegralU5.two_rows_admit_length_three_fit
    IntegralU5.three_row_witness_pairwise_dist_le_six.1
  exact h ⟨Z, ha, hb, wordLen_one 3⟩

def source : Registration arena
    (type_of% @IntegralU5.three_row_witness_no_length_three_fit) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.three_row_witness_no_length_three_fit, productOne, rejected⟩
  sensitivity := sensitivity arena.Law productActual productOne rejected
  dependence := productDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.three_row_witness_no_length_three_fit) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.three_row_witness_no_length_three_fit.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowObstruction.three_row_witness_no_length_three_fit.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs productActual.readout productActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end three_row_witness_no_length_three_fit

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowObstruction
