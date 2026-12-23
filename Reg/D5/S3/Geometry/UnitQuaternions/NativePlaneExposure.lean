import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.NativePlaneExposure
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.NativePlaneExposure
open _root_.D5.S3.Geometry.UnitQuaternions.NativePlaneExposure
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
  Law observer := nativePlaneLaw (observer.readout () ())

private theorem erased_fails : ¬comparisonArena.Law erased := by
  intro law
  obtain ⟨w,r,_,_,_,lower⟩ := (law (1/2) ⟨le_rfl,by norm_num⟩).2
  have h := lower ex
  change sharp (1/2) * frob ex ≤ ∑ i, w i * (0:ℝ)^2 at h
  norm_num [sharp,frob,ex] at h

def registrationEvidence : Registration comparisonArena (type_of% (@sharp_native_plane_exposure)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_native_plane_exposure, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity comparisonArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_native_plane_exposure) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NativePlaneExposure.sharp_native_plane_exposure.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NativePlaneExposure.registrationEvidence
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
    owner := `D5.S3.Geometry.UnitQuaternions.NativePlaneExposure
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

abbrev wordArena : Arena where
  signature := comparisonSignature
  Law observer := nativeWordLaw (observer.readout () ())

private theorem erased_word_fails : ¬wordArena.Law erased := by
  intro law
  obtain ⟨r,g₁,g₂,_,gain⟩ := law.2
  have h := gain ex
  change registeredGain*frob ex ≤ ∑ _i : Fin 6,(1/6:ℝ)*(0:ℝ)^2 at h
  norm_num [registeredGain,frob,ex] at h

def wordEvidence : Registration wordArena (type_of% (@registered_word_exposure)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@registered_word_exposure, erased, erased_word_fails⟩
  sensitivity := SingleDependentReadout.sensitivity wordArena.Law measured erased erased_word_fails
  dependence := depends

def wordAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@registered_word_exposure) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NativePlaneExposure.registered_word_exposure.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NativePlaneExposure.wordEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordArena ⟨wordEvidence⟩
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
    owner := `D5.S3.Geometry.UnitQuaternions.NativePlaneExposure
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

end Reg.D5.S3.Geometry.UnitQuaternions.NativePlaneExposure
