import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilLimitingSecant
import Reg.Support.SingleDependentReadout

/-! A source-bound audit of the uniform secant readout. -/

namespace Reg.D5.S3.Analytic.Polynomial.DencilLimitingSecant

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature
    (fun _ t x => (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {t x : ℝ}, 0 < t → t < 1 → -1 < x → x < 1 →
    (19 / 240) * (1 - t) ≤ R.readout () t x ∧
    (1 / 4 ≤ x + 1 → (8 / 125) * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (t := 1 / 2) (x := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  norm_num [rejected, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(1 : ℝ) / 2, -1, 0, ?_⟩
  have h := (limitingCorrelationIntegral_secant_explicit (t := 1 / 2) (x := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  intro he
  norm_num [actual, realize] at he h
  linarith

def family : Registration arena (type_of% @limitingCorrelationIntegral_secant_explicit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@limitingCorrelationIntegral_secant_explicit, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@limitingCorrelationIntegral_secant_explicit) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilLimitingSecant.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilLimitingSecant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ t x => (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilLimitingSecant
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Moments

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {t x : ℝ}, 0 < t → t < 1 → -1 < x → x < 1 →
    (1 - t) * (118129 / 2025000 + (3 * (x + 1) / 4) *
      (118129 / 2025000 - 8761331 / 318937500)) ≤ R.readout () t x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (t := 1 / 2) (x := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [rejected, realize] at hbad

def family : Registration arena (type_of% @limitingCorrelationIntegral_secant_moments) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@limitingCorrelationIntegral_secant_moments, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@limitingCorrelationIntegral_secant_moments) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilLimitingSecant.Moments.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilLimitingSecant.Moments.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ t x => (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilLimitingSecant
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Moments

end

end Reg.D5.S3.Analytic.Polynomial.DencilLimitingSecant
