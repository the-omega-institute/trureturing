import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer
open _root_.D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer
open _root_.D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Finset

abbrev comparisonSignature := SingleDependentReadout.signature Unit (fun _ => Observation)
  (fun _ => ℝ)
def measured : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ p => reading p) (fun e => nomatch e)
def erased : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def tangent : Ray := ⟨0,1,0,by norm_num⟩

private theorem depends : ObservationalDependence comparisonSignature measured := by
  intro _
  refine ⟨(),⟨tangent,eu⟩,⟨tangent,ev⟩,?_⟩
  change reading ⟨tangent,eu⟩ ≠ reading ⟨tangent,ev⟩
  norm_num [reading,intensity,tangent,eu,ev]

abbrev comparisonArena : Arena where
  signature := comparisonSignature
  Law observer := fourthMomentLaw (observer.readout () ())

private theorem erased_fails : ¬comparisonArena.Law erased := by
  intro law
  obtain ⟨w,r,k,_,_,_,_,lower⟩ := law.2 0 (by norm_num)
  have h := lower ex
  change envelope ‖(0:ℂ)‖ * frob ex ≤ ∑ i, w i * (0:ℝ)^2 at h
  norm_num [envelope,frob,ex] at h

def registrationEvidence : Registration comparisonArena (type_of% (@sharp_fourth_azimuthal_transfer)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_fourth_azimuthal_transfer, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity comparisonArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_fourth_azimuthal_transfer) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer.sharp_fourth_azimuthal_transfer.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the directional quadratic reading of a real symmetric contrast.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer
