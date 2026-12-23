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

namespace ConeChart

open scoped ComplexConjugate

abbrev signature := SingleDependentReadout.signature Unit (fun _ => Ray) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ _ r => angular r) (fun e => nomatch e)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependent : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), onCone 1 (by simp), onCone (-1) (by simp), ?_⟩
  change angular (onCone 1 _) ≠ angular (onCone (-1) _)
  rw [angle_onCone, angle_onCone]
  norm_num

abbrev unitArena : Arena where
  signature := signature
  Law q := ∀ r : Ray, r.a ^ 2 = 1 / 5 →
    q.readout () () r * conj (q.readout () () r) = 1

private theorem zeroUnitFails : ¬unitArena.Law zeroReadout := by
  intro law
  let r := onCone 1 (by simp)
  have lat : r.a ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have bad := law r lat
  change (0 : ℂ) * conj 0 = 1 at bad
  norm_num at bad

abbrev inverseArena : Arena where
  signature := signature
  Law q := ∀ (z : ℂ) (hz : z * conj z = 1), q.readout () () (onCone z hz) = z

private theorem zeroInverseFails : ¬inverseArena.Law zeroReadout := by
  intro law
  have bad := law 1 (by simp)
  change (0 : ℂ) = 1 at bad
  norm_num at bad

def unitEvidence : Registration unitArena (type_of% (@angle_unit)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@angle_unit, zeroReadout, zeroUnitFails⟩
  sensitivity := SingleDependentReadout.sensitivity unitArena.Law actual zeroReadout zeroUnitFails
  dependence := dependent

def unitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_unit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.angle_unit.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.ConeChart.unitEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨unitArena⟩
  objectArena := .source ⟨unitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unitArena ⟨unitEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => angular r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def inverseEvidence : Registration inverseArena (type_of% (@angle_onCone)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@angle_onCone, zeroReadout, zeroInverseFails⟩
  sensitivity := SingleDependentReadout.sensitivity inverseArena.Law actual zeroReadout zeroInverseFails
  dependence := dependent

def inverseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_onCone) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.angle_onCone.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame.ConeChart.inverseEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena⟩
  objectArena := .source ⟨inverseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inverseArena ⟨inverseEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => angular r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConeChart

end Reg.D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
