import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.TwoRowFit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates
import Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric

/-! The product observation in a common right fit for two rows. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.TwoRowFit

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.IntegralU5

open Coordinates (productObs productActual productDepends)
open GroupAndMetric (distanceRefl)

private def far : U5 := ⟨4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def productFar : Realization productObs :=
  realize productObs (fun _ _ _ _ => far) (fun e => nomatch e)

namespace two_rows_admit_length_three_fit

private abbrev arena : Arena where
  signature := productObs
  Law R := ∀ {X Y : U5},
    WordDistLe 6 X Y → ∃ Z : U5, HasWordLenLe 3 (R.readout () () X Z) ∧ HasWordLenLe 3 (Y * Z)

private theorem rejected : ¬ arena.Law productFar := by
  intro h
  obtain ⟨Z, hfar, _⟩ := h (distanceRefl 6 1)
  have hb := IntegralU5.horiz_l1_le_wordLen hfar
  have hn : horizontalNorm far = 4 := by decide
  change horizontalNorm far ≤ 3 at hb
  omega

def source : Registration arena (type_of% @IntegralU5.two_rows_admit_length_three_fit) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.two_rows_admit_length_three_fit, productFar, rejected⟩
  sensitivity := sensitivity arena.Law productActual productFar rejected
  dependence := productDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.two_rows_admit_length_three_fit) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.two_rows_admit_length_three_fit.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.TwoRowFit.two_rows_admit_length_three_fit.source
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.TwoRowFit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end two_rows_admit_length_three_fit

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.TwoRowFit
