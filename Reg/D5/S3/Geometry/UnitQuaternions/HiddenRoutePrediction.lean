import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction
open _root_.D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open scoped Quaternion

abbrev riskSignature :=
  SingleDependentReadout.signature Instrument (fun _ => Predictor) (fun _ => ℝ)

def measured : Realization riskSignature :=
  realize riskSignature (fun _ e p => measuredLoss e p) (fun e => nomatch e)

def erased : Realization riskSignature :=
  realize riskSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def calibration : Instrument := ⟨fun _ _ => 0, 0, 0, 0⟩
private def offset : Predictor := fun g h => best calibration g h + 1

private theorem offset_ne : offset ≠ best calibration := by
  intro h
  let g : _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.Gate := ((true,true,true),(true,true,true))
  have e := congrFun (congrFun h g) g
  change best calibration g g + 1 = best calibration g g at e
  linarith

private theorem depends : ObservationalDependence riskSignature measured := by
  intro _
  refine ⟨calibration, best calibration, offset, ?_⟩
  intro h
  change measuredLoss calibration (best calibration) = measuredLoss calibration offset at h
  have law := (hidden_route_prediction calibration).1
  exact offset_ne ((law offset).2.2.mp (h.symm.trans ((law _).2.2.mpr rfl)))

abbrev riskArena : Arena where
  signature := riskSignature
  Law observer := ∀ e, riskLaw e (observer.readout () e)

private theorem erased_fails : ¬riskArena.Law erased := by
  intro law
  have visible := (law calibration).1
  exact offset_ne ((visible offset).2.2.mp ((visible (best calibration)).2.2.mpr rfl))

def registrationEvidence : Registration riskArena (type_of% (@hidden_route_prediction)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@hidden_route_prediction, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity riskArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hidden_route_prediction) (Realization riskSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction.hidden_route_prediction.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨riskArena⟩
  objectArena := .source ⟨riskArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source riskArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize riskSignature (fun _ e p => measuredLoss e p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The chosen predictor varies the squared error while the full gate law stays fixed.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction
