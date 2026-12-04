import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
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
  Law observer := frameLaw (observer.readout () ())

private theorem zero_pentagon_fails :
    ¬∃ r : Fin 5 → Ray, measuredGain (fun _ => 1/5) r (4/25) (erased.readout () ()) := by
  rintro ⟨r, lower⟩
  have h := lower ex
  change (4/25:ℝ)*frob ex ≤ ∑ _i : Fin 5,(1/5:ℝ)*0^2 at h
  norm_num [frob,ex] at h

private theorem erased_fails : ¬comparisonArena.Law erased :=
  fun law => zero_pentagon_fails law.2.2.2.1

def registrationEvidence : Registration comparisonArena (type_of% (@directional_intensity_frame)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@directional_intensity_frame, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity comparisonArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@directional_intensity_frame) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.directional_intensity_frame.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.registrationEvidence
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
    owner := `D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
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

abbrev signedArena : Arena where
  signature := comparisonSignature
  Law observer := signedThresholdLaw (observer.readout () ())

private theorem signedErasedFails : ¬signedArena.Law erased :=
  fun law => zero_pentagon_fails law.2

def signedRegistrationEvidence : Registration signedArena (type_of% (@signed_threshold_count)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@signed_threshold_count, erased, signedErasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity signedArena.Law measured erased signedErasedFails
  dependence := depends

def signedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_threshold_count) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.signed_threshold_count.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.signedRegistrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨signedArena⟩
  objectArena := .source ⟨signedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signedArena ⟨signedRegistrationEvidence⟩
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
    owner := `D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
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

end Reg.D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
