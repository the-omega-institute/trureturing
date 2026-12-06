import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension

noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension

abbrev sig : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ d => d) (fun e => nomatch e)
def threeAxes : Realization sig := realize sig (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q := ∀ (d : ℕ) (s t : ℝ), Realizable (Q.readout () () d) s t ↔ Allowed d s t

private theorem capped_fails : ¬arena.Law threeAxes := by
  intro h
  have four : Allowed 4 0 0 := by norm_num [Allowed]
  have missing := (visibility_iff 3 0 0).mp ((h 4 0 0).mpr four)
  norm_num [Allowed] at missing

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@visibility_iff, threeAxes, capped_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨threeAxes, fun j h => (h (Subsingleton.elim j i)).elim, rfl, capped_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨(), 3, 4, by change (3 : ℕ) ≠ 4; decide⟩

def dimensionRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@visibility_iff) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension.visibility_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension
