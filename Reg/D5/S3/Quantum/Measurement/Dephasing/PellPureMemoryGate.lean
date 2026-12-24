import D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate

open _root_.D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature : Signature :=
  SingleDependentReadout.signature (ℤ × ℤ × DataVector) (fun _ => List ℕ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature
    (fun _ p gaps => slotWeights (readActual p.1 p.2.1 gaps (prepareSlotZero p.2.2)) 1)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ a d : ℤ, a^2+1=2*d^2 →
    ∀ (gaps : List ℕ) (v : DataVector), (∑ k, (v k)^2 = 1) →
      r.readout () (a,d,v) gaps = (1-(1-2*(2/(2*(d : ℚ))^2))^oddGapCount gaps)/2

private def firstData : DataVector := ![1,0]

private theorem firstData_unit : ∑ k, (firstData k)^2 = 1 := by
  simp [firstData, Fin.sum_univ_two]

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro all
  have bad := all 7 5 (by decide) [1,1] firstData firstData_unit
  change (0 : ℚ) = (1-(1-2*(2/(2*(5 : ℚ))^2))^oddGapCount [1,1])/2 at bad
  norm_num [oddGapCount] at bad

private theorem depends : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(7,5,firstData), [2], [1,1], ?_⟩
  change slotWeights (readActual 7 5 [2] (prepareSlotZero firstData)) 1 ≠
    slotWeights (readActual 7 5 [1,1] (prepareSlotZero firstData)) 1
  rw [actual_schedule_miss 7 5 (by decide) [2] firstData firstData_unit,
      actual_schedule_miss 7 5 (by decide) [1,1] firstData firstData_unit]
  norm_num [oddGapCount]

def source : Registration arena (type_of% (@actual_schedule_miss)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_schedule_miss, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_schedule_miss) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate.actual_schedule_miss.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p gaps => slotWeights (readActual p.1 p.2.1 gaps (prepareSlotZero p.2.2)) 1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate
    definition := none
    coordinates := #[0,1,4]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := some #["fn","arg","fn","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.PellPureMemoryGate
