import D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat
noncomputable section
open _root_.D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Setting
  (fun _ => Bool) (fun _ => ℚ × ℚ × ℚ)

def actual : Realization signature :=
  realize signature (fun _ setting lift => observe setting lift) (fun e => nomatch e)

/-- The instrument uses the positive lift for both settings of the lift bit. -/
def blind : Realization signature :=
  realize signature (fun _ setting _ => observe setting true) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (s : Setting) (lift : Bool),
    R.readout () s lift = (2, -48/25 * sign s.forward, -3/5 * sign lift)

private def initial : Setting := ⟨(false,false),true,0⟩

private theorem lift_changes : observe initial true ≠ observe initial false := by
  rw [two_beat_sign_readings, two_beat_sign_readings]
  norm_num [sign]

private theorem blind_fails : ¬ arena.Law blind := by
  intro law
  apply lift_changes
  exact (law initial false).trans (two_beat_sign_readings initial false).symm

private theorem varies : ObservationalDependence signature actual := by
  intro _
  exact ⟨initial, true, false, lift_changes⟩

def evidence : Registration arena (type_of% @two_beat_sign_readings) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_beat_sign_readings,blind,blind_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_beat_sign_readings) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ setting lift => observe setting lift) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat
