import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.FejerFirstQuadrature
import Reg.Support.SingleDependentReadout

/-! The selected observation is polynomial evaluation in the Lebesgue integral.
The sample evaluations, positive weights and normalization stay in the law. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.FejerFirstQuadrature

open _root_.D5.S3.Analytic.FejerFirstQuadrature
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Polynomial
open scoped BigOperators Interval

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Polynomial ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => p.eval x) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_ : 0 < m),
    (∀ i : Fin m, 0 < weight i) ∧ (∑ i : Fin m, weight i) = 1 ∧
      ∀ p : ℝ[X], p.degree < m →
        (∑ i : Fin m, weight i * p.eval (node i)) =
          ∫ x in (1 : ℝ)..2, R.readout () p x

private theorem zeroReadout_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨_, mass, exactness⟩ := @h 1 (by norm_num)
  have hbad := exactness 1 (by norm_num)
  simp only [Polynomial.eval_one, mul_one, zeroReadout, realize, intervalIntegral.integral_zero]
    at hbad
  rw [mass] at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(X : ℝ[X]), 1, 2, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @fejer_first_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fejer_first_exact, zeroReadout, zeroReadout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zeroReadout_rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fejer_first_exact) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.FejerFirstQuadrature.fejer_first_exact.audit
  realizationName := `Reg.D5.S3.Analytic.FejerFirstQuadrature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.FejerFirstQuadrature
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "body", "arg",
        "fn", "fn", "fn", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.FejerFirstQuadrature
