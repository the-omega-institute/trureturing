import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Reg.D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction
open _root_.Reg.Support

abbrev signature : Signature :=
  SingleDependentReadout.signature ℚ (fun _ => ℚ) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ A B => ((1-A)*(1-B))^2-8*A*B)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1/4, 1/4, 1/8, ?_⟩
  norm_num [actual, realize]

namespace Critical

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (A B : ℚ), 0 < A → 0 < B → A+B < 1 →
    R.readout () A B ≠ 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num)
  norm_num [erased, realize] at h

def evidence : Registration arena (type_of% (@critical_discriminant_ne_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@critical_discriminant_ne_zero, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@critical_discriminant_ne_zero) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction.critical_discriminant_ne_zero.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction.Critical.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ A B => ((1-A)*(1-B))^2-8*A*B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Critical

namespace Separation

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (A B w : ℚ), 0 < A → 0 < B → A+B < 1 →
    ((1-A)*(1-B))^2-8*A*B = w^2 →
    0 < R.readout () A B ∧
    1/((A.den : ℚ)*(B.den : ℚ)) ≤ |w|

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (3/14) (3/14) (23/196) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hbad := h.1
  norm_num [erased, realize] at hbad

def evidence : Registration arena (type_of% (@square_discriminant_separation)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@square_discriminant_separation, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@square_discriminant_separation) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction.square_discriminant_separation.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction.Separation.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ A B => ((1-A)*(1-B))^2-8*A*B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Separation

end Reg.D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction
