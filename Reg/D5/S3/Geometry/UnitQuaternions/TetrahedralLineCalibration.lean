import D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration
noncomputable section
open _root_.D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Axis
  (fun _ => Pose) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ n p => reading n p) (fun e => nomatch e)

/-- A meter that reports perfect agreement for every relative pose. -/
def blind : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n p, Calibration n p (R.readout () n p)

private def start : Pose := (diagonal,0)
private def turn : Pose := (diagonal,Real.pi)

private theorem two_readings : reading coordinate start=0 ∧ reading coordinate turn=8/9 := by
  have first := (line_calibration_law coordinate start).1
  have last := (line_calibration_law coordinate turn).2.2.2.2.1
  constructor
  · simpa [start] using first
  · simpa [reading,turn,fourth,coordinate] using last

private theorem blind_fails : ¬arena.Law blind := by
  intro h
  have eq := (h coordinate turn).1.trans (line_calibration_law coordinate turn).1.symm
  change (0:ℝ)=reading coordinate turn at eq
  rw [two_readings.2] at eq
  norm_num at eq

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨coordinate,start,turn,?_⟩
  change reading coordinate start ≠ reading coordinate turn
  rw [two_readings.1,two_readings.2]
  norm_num

def evidence : Registration arena (type_of% @line_calibration_law) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨line_calibration_law,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@line_calibration_law) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => reading n p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration
