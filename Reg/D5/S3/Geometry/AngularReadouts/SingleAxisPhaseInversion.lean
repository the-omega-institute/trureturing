import D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
noncomputable section
open _root_.D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Readings
  (fun _ => Rotation) (fun _ => ℝ × ℝ)

def actual : Realization signature :=
  realize signature (fun _ n p => prediction n p) (fun e => nomatch e)

/-- The comparison meter predicts two zero terminal readings for every trial. -/
def blind : Realization signature :=
  realize signature (fun _ _ _ => (0,0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n p, Classification n p (R.readout () n p)

private def trial : Readings := ⟨1,-1,0,1,0⟩

private theorem observations : prediction trial identity=(1,0) ∧ prediction trial halfTurn=(-1,0) := by
  norm_num [prediction,expose,calibrate,trial,identity,halfTurn]

private theorem blind_fails : ¬arena.Law blind := by
  intro h
  have eq := (h trial identity).1
  change ((0,0):ℝ × ℝ)=prediction trial identity at eq
  rw [observations.1] at eq
  norm_num at eq

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨trial,identity,halfTurn,?_⟩
  change prediction trial identity ≠ prediction trial halfTurn
  rw [observations.1,observations.2]
  norm_num

def evidence : Registration arena (type_of% @five_exposure_inverse) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨five_exposure_inverse,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@five_exposure_inverse) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion.unit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => prediction n p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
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
end Reg.D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
