import D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Observation of the dephasing strength at which the partial transpose is tested. -/

namespace Reg.D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose

open Matrix
open scoped ComplexOrder
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open _root_.D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u v

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ t => t) (fun e => nomatch e)

private def atOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def atZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

/-- A `2 × 2` array whose only zero is the missing corner. -/
private def corner : ULift.{u} Bool → ULift.{v} Bool → ℂ :=
  fun i j => if i.down = false ∧ j.down = false then 0 else 1

private theorem corner_zero : corner ⟨false⟩ ⟨false⟩ = 0 := by simp [corner]
private theorem corner_row : corner ⟨false⟩ ⟨true⟩ ≠ 0 := by simp [corner]
private theorem corner_column : corner ⟨true⟩ ⟨false⟩ ≠ 0 := by simp [corner]

private abbrev missingCornerArena : Arena where
  signature := signature
  Law R := ∀ {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B] (c : A → B → ℂ)
    {η : ℝ} (_ : η < 1) {i i' : A} {j j' : B} (_ : c i j = 0) (_ : c i j' ≠ 0)
    (_ : c i' j ≠ 0), ¬ (partialTranspose (dephasedPure c (R.readout () () η))).PosSemidef

private theorem missingCorner_rejected : ¬ missingCornerArena.{u, v}.Law atOne := by
  intro h
  refine h corner.{u, v} (η := 0) zero_lt_one corner_zero corner_row corner_column ?_
  change (partialTranspose (dephasedPure corner.{u, v} 1)).PosSemidef
  obtain ⟨t, ht, hiff, -⟩ := exists_ppt_threshold corner.{u, v}
  exact (hiff 1 ⟨zero_le_one, le_rfl⟩).2 ht.2

def missingCornerFamily : Registration missingCornerArena.{u, v}
    (type_of% @missing_corner_not_ppt.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@missing_corner_not_ppt, atOne, missingCorner_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ missingCorner_rejected
  dependence := depends

def missingCornerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@missing_corner_not_ppt.{u, v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose.missing_corner_not_ppt.__information_unit
  realizationName := ``missingCornerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨missingCornerArena⟩
  objectArena := .source ⟨missingCornerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source missingCornerArena ⟨missingCornerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev thresholdArena : Arena where
  signature := signature
  Law R := ∀ {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (c : A → B → ℂ), ∃ η₀ ∈ Set.Icc (0 : ℝ) 1,
      (∀ η ∈ Set.Icc (0 : ℝ) 1,
        (partialTranspose (dephasedPure c (R.readout () () η))).PosSemidef ↔ η₀ ≤ η) ∧
      (η₀ = 0 ↔ ∃ (x : A → ℂ) (y : B → ℂ), ∀ i j, c i j = x i * y j) ∧
      (η₀ = 1 ↔ ∃ i i' j j', c i j = 0 ∧ c i j' ≠ 0 ∧ c i' j ≠ 0)

private theorem threshold_rejected : ¬ thresholdArena.{u, v}.Law atZero := by
  intro h
  obtain ⟨t, ht, hiff, -⟩ := h corner.{u, v}
  exact missing_corner_not_ppt corner.{u, v} zero_lt_one corner_zero corner_row corner_column
    ((hiff 1 ⟨zero_le_one, le_rfl⟩).2 ht.2)

def thresholdFamily : Registration thresholdArena.{u, v}
    (type_of% @exists_ppt_threshold.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_ppt_threshold, atZero, threshold_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ threshold_rejected
  dependence := depends

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_ppt_threshold.{u, v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose.exists_ppt_threshold.__information_unit
  realizationName := ``thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdArena⟩
  objectArena := .source ⟨thresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source thresholdArena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "fn", "arg", "body", "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose
