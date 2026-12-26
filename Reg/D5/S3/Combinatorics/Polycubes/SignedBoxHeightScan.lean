import D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Threshold readout for signed box height scans. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan

open _root_.D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev thresholdSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)

private def actualThreshold : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ z => z) (fun e => nomatch e)

private def zeroThreshold : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem threshold_depends : ObservationalDependence thresholdSignature actualThreshold := by
  intro _
  exact ⟨(), 0, 1, Int.zero_ne_one⟩

private abbrev thresholdArena : Arena where
  signature := thresholdSignature
  Law T := ∀ {n : Nat} (width : Fin n → Nat) (cols : List (Column n)) (z : Int),
    (∀ (initial : Box width) (_lo : ∀ j, negativeCapacity j cols ≤ (initial j).val)
      (_hi : ∀ j, (initial j).val + positiveCapacity j cols ≤ width j) (x : Box width),
      (∃ h, (allHeightTables initial cols).get (boxIndex width x) = some h ∧
        T.readout () () z ≤ h) ↔ ∃ h, rawReach cols (delta initial x) h ∧ z ≤ h) ∧
    (∀ (d : Fin n → Int) (h : Int) (j : Fin n), rawReach cols d h →
      -(negativeCapacity j cols : Int) ≤ d j ∧ d j ≤ positiveCapacity j cols) ∧
    visitBudget width cols ≤ (6 * cols.length + 2) * boxCard width

private theorem reject_zero_threshold : ¬ thresholdArena.Law zeroThreshold := by
  intro law
  let width : Fin 0 → Nat := fun j => j.elim0
  let initial : Box width := fun j => j.elim0
  have test := (law width [] 1).1 initial (fun j => j.elim0) (fun j => j.elim0) initial
  have first : (allHeightTables initial []).get (boxIndex width initial) = some 0 := by
    simp [allHeightTables, Vector.get]
    funext j
    exact j.elim0
  obtain ⟨height, reached, lower⟩ := test.mp ⟨0, first, le_rfl⟩
  have h0 : height = 0 := reached.2
  omega

def thresholdFamily : Registration thresholdArena (type_of% @height_table_spec) where
  actual := actualThreshold
  bridge := Iff.rfl
  variation := ⟨@height_table_spec, zeroThreshold, reject_zero_threshold⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_zero_threshold
  dependence := threshold_depends

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@height_table_spec) (Realization thresholdSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan.height_table_spec.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdArena⟩
  objectArena := .source ⟨thresholdArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source thresholdArena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ z => z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.SignedBoxHeightScan
