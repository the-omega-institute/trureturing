import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap
open _root_.D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev overlapSignature := SingleDependentReadout.signature Unit (fun _ => Trial) (fun _ => ℕ)
def measured : Realization overlapSignature :=
  realize overlapSignature (fun _ _ T => overlap T) (fun e => nomatch e)
def erased : Realization overlapSignature :=
  realize overlapSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def catalogue (labels : Finset ℕ) : Record :=
  ⟨labels,⟨fun n => (n:ℝ), Nat.cast_injective⟩⟩

private theorem depends : ObservationalDependence overlapSignature measured := by
  intro _
  refine ⟨(),(catalogue ∅,catalogue ∅),(catalogue {0},catalogue {0}),?_⟩
  change overlap (catalogue ∅,catalogue ∅) ≠ overlap (catalogue {0},catalogue {0})
  simp [overlap,matched,catalogue]
  decide

abbrev overlapArena : Arena where
  signature := overlapSignature
  Law observer := ∀ (T : Trial) (k : ℕ), 0<k → recognizes T k →
    (k≤overlap T → matched T.1 T.2=matched T.2 T.1) ∧
      observer.readout () () T ≤ max (k-1) (T.1.ranks∩T.2.ranks).card

private theorem erased_fails : ¬overlapArena.Law erased := by
  intro law
  have vac : recognizes (catalogue ∅,catalogue ∅) 1 := by
    intro A B h _ size _ _
    have empty : A=∅ := Finset.subset_empty.mp h
    simp [empty] at size
  have bad := (law (catalogue ∅,catalogue ∅) 1 (by decide) vac).2
  change 1 ≤ max (1-1) ((∅ : Finset ℕ) ∩ ∅).card at bad
  simp at bad

def registrationEvidence : Registration overlapArena (type_of% (@recognized_overlap)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@recognized_overlap, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity overlapArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recognized_overlap) (Realization overlapSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap.recognized_overlap.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨overlapArena⟩
  objectArena := .source ⟨overlapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source overlapArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize overlapSignature (fun _ _ T => overlap T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of distinct common unlabelled outputs of the two calibrated records.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap
