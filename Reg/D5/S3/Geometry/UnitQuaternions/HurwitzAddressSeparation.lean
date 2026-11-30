import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation

noncomputable section
open scoped Quaternion
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation

namespace Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation



abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Gate) (fun _ => Gate) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ a b => cross a b) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (s t : Gate),
    (R.readout () s t = 0 ↔ s = t) ∧ (s ≠ t → (5:ℝ)/162 ≤ |cross s t|) ∧
    (∃ u v : Gate, u ≠ v ∧ |cross u v| = (5:ℝ)/162) ∧
    dot directInput directInput = 1 ∧ dot brokenInput brokenInput = 1 ∧
    dot directInput brokenInput = 0

private def sample (b : Bool) : Gate := ((b,false,false),(false,false,false))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have eq := (h (sample false) (sample true)).1.mp rfl
  exact (by decide : sample false ≠ sample true) eq

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨sample false,sample false,sample true,?_⟩
  change cross (sample false) (sample false) ≠ cross (sample false) (sample true)
  rw [(calibrated_address_gap (sample false) (sample false)).1.mpr rfl]
  intro hn
  exact (by decide : sample false ≠ sample true)
    ((calibrated_address_gap (sample false) (sample true)).1.mp hn.symm)

def source : Registration arena (type_of% (@calibrated_address_gap)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@calibrated_address_gap, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@calibrated_address_gap) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a b => cross a b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg","fn","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.HurwitzAddressSeparation
