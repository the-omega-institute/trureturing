import D5.S3.Quantum.Instruments.ConjugatePilotRadius
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Instruments.ConjugatePilotRadius
noncomputable section
open _root_.D5.S3.Quantum.Instruments.ConjugatePilotRadius
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Setup
  (fun P => Law P × Law P) (fun _ => Table × Table)

def actual : Realization signature :=
  realize signature (fun _ P w => pairRead P w) (fun e => nomatch e)

/-- A detector that discards the negative-phase table and reports the full positive-phase table twice. -/
def repeated : Realization signature :=
  realize signature (fun _ P w => ((pairRead P w).1,(pairRead P w).1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ P ε, (∃ w : Law P × Law P, Fits ε (R.readout () P w)) ↔ radius P≤ε

private def calibration : Setup where
  g := 1
  k := 1
  α := Real.pi/2
  β := Real.pi/2
  δ := 1/2
  positiveG := by norm_num
  positiveK := by norm_num
  budget := by constructor <;> norm_num
  sinPilot := by simp
  cosPilot := by simp
  sinSwap := by simp
  forward := by norm_num

private def stay : Law calibration := ⟨0,0,by norm_num [calibration],by norm_num⟩
private def swap : Law calibration := ⟨1/2,0,by norm_num [calibration],by norm_num⟩

private theorem repeated_fails : ¬arena.Law repeated := by
  intro h
  have test := (h calibration 0).mp
    ⟨(stay,stay),minor calibration true stay,fun _ _ => by simp [repeated,realize,pairRead],
      fun _ _ => by simp [repeated,realize,pairRead]⟩
  norm_num [radius,signal,width,calibration] at test

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨calibration,(stay,stay),(swap,stay),?_⟩
  intro eq
  have h := congrArg (fun x : Table × Table => x.1 false true) eq
  change minor calibration true stay false true=minor calibration true swap false true at h
  norm_num [minor,realMoment,imagMoment,calibration,stay,swap] at h

def evidence : Registration arena (type_of% @sharp_error_radius) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_error_radius,repeated,repeated_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual repeated repeated_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_error_radius) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Instruments.ConjugatePilotRadius.unit
  realizationName := `Reg.D5.S3.Quantum.Instruments.ConjugatePilotRadius.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P w => pairRead P w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Instruments.ConjugatePilotRadius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg","arg","body","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Instruments.ConjugatePilotRadius
