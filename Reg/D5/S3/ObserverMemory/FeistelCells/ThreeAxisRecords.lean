import D5.S3.ObserverMemory.FeistelCells.ThreeAxisRecords
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the number of records of the 12-bit cell as a function of the number of axes with
flux `1`. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.ThreeAxisRecords

open _root_.D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.FeistelCells.ConstantFlux
open _root_.D5.S3.ObserverMemory.FeistelCells.ThreeAxisRecords
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev countSignature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def countActual : Realization countSignature :=
  realize countSignature (fun _ _ j => recordCount j) (fun e => nomatch e)

private def countRejected : Realization countSignature :=
  realize countSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev countArena : Arena where
  signature := countSignature
  Law R := ∀ (E : Bits 3),
    (∀ s : State 3, {s' | SameRecord E s s'}.ncard = 1 ∨ {s' | SameRecord E s s'}.ncard = 2) ∧
    Nat.card (ControlledCompletion (fun (_ : Unit) => ringTick E) output) =
      R.readout () () (Finset.univ.filter fun k => E k = 1).card

private theorem count_rejected : ¬ countArena.Law countRejected := by
  intro h
  have h1 := (h 0).2
  rw [(threeAxis_records 0).2] at h1
  change recordCount _ = 0 at h1
  generalize (Finset.univ.filter fun k => (0 : Bits 3) k = 1).card = j at h1
  rcases j with _ | _ | _ | j <;> simp [recordCount] at h1

private theorem count_dependence : ObservationalDependence countSignature countActual := by
  intro i
  cases i
  exact ⟨(), 0, 3, by decide⟩

def countSource : Registration countArena (type_of% @threeAxis_records) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨threeAxis_records, countRejected, count_rejected⟩
  sensitivity := sensitivity countArena.Law countActual countRejected count_rejected
  dependence := count_dependence

def countAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeAxis_records) (Realization countSignature) Unit Unit where
  unitName := .str ``threeAxis_records "audit"
  realizationName := ``countSource
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature countActual.readout countActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ThreeAxisRecords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.ThreeAxisRecords
