import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

noncomputable section
open scoped Quaternion
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

namespace Reg.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

namespace Moment

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℍ[ℝ]) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ v => moment v) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (w : List Gate) (v : ℍ[ℝ]), moment (run w v) = R.readout () () v

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h [] 1
  change moment (1 : ℍ[ℝ]) = 0 at bad
  norm_num [moment, sign] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change moment (0 : ℍ[ℝ]) ≠ moment 1
  norm_num [moment, sign]

def source : Registration arena (type_of% (@native_word_moment)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@native_word_moment, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@native_word_moment) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.Moment.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.Moment.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => moment v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Moment

namespace Endpoint

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ a => Real.tan a) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : Option ℕ) (a : ℝ), 0<a → a<Real.pi/4 →
    (coincides n (R.readout () () a) ↔ a=Real.pi/8)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have pi := Real.pi_pos
  have same : coincides none 0 := by
    refine ⟨[],[],false,true,by simp,?_⟩
    norm_num [run,broken,direct,sign]
  have bad := (h none (Real.pi/12) (by linarith) (by linarith)).mp same
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(),0,Real.pi/4,?_⟩
  change Real.tan 0 ≠ Real.tan (Real.pi/4)
  norm_num [Real.tan_zero, Real.tan_pi_div_four]

def source : Registration arena (type_of% (@native_coincidence_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@native_coincidence_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@native_coincidence_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.Endpoint.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.Endpoint.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => Real.tan a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Endpoint

end Reg.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
