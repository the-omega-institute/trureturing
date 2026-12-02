import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.CauchyPolynomialApproximation
import Reg.Support.SingleDependentReadout

/-! The selected observation is the complex norm of the approximation residual.
The disk, coefficient evaluations, polynomial degrees and numerical bounds stay
in the source laws. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.CauchyPolynomialApproximation

open _root_.D5.S3.Analytic.CauchyPolynomialApproximation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Complex Finset LeanInformationAudit Metric Polynomial Set
open scoped BigOperators NNReal

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def oneReadout : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  norm_num [actual, realize]

def remainderArena : Arena where
  signature := signature
  Law R := ∀ {f : ℂ → ℂ} {c : ℂ} {r : ℝ≥0}
      (_ : 0 < r) (_ : DifferentiableOn ℂ f (closedBall c r))
      {M : ℝ} (_ : ∀ w ∈ sphere c r, ‖f w‖ ≤ M)
      (d : ℕ) {q : ℝ} (_ : 0 ≤ q) (_ : q < 1)
      {z : ℂ} (_ : ‖z - c‖ ≤ q * (r : ℝ)),
      R.readout () () (f z - ∑ n ∈ range (d + 1), cauchyPowerSeries f c r n (fun _ => z - c))
        ≤ M * q ^ (d + 1) / (1 - q)

private theorem remainder_rejected : ¬ remainderArena.Law oneReadout := by
  intro h
  have hf : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) (closedBall 0 1) :=
    differentiableOn_const _
  have hb : ∀ z ∈ sphere (0 : ℂ) 1, ‖(0 : ℂ)‖ ≤ (0 : ℝ) := by simp
  have hc := @h (fun _ => 0) 0 1 (by norm_num) hf 0 hb 0 0 (by norm_num) (by norm_num)
    0 (by norm_num)
  norm_num [oneReadout, realize] at hc

def remainderFamily : Registration remainderArena (type_of% @cauchy_taylor_remainder_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cauchy_taylor_remainder_le, oneReadout, remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    remainderArena.Law actual oneReadout remainder_rejected
  dependence := dependence

def remainderAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@cauchy_taylor_remainder_le) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.CauchyPolynomialApproximation.cauchy_taylor_remainder_le.audit
  realizationName := `Reg.D5.S3.Analytic.CauchyPolynomialApproximation.remainderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨remainderArena⟩
  objectArena := .source ⟨remainderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source remainderArena ⟨remainderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.CauchyPolynomialApproximation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def polynomialArena : Arena where
  signature := signature
  Law R := ∀ {f : ℂ → ℂ} {B A : ℝ}
      (_ : DifferentiableOn ℂ f (closedBall (((3 / 2 : ℝ) : ℂ)) 1))
      (_ : ∀ z ∈ sphere (((3 / 2 : ℝ) : ℂ)) 1, ‖f z‖ ≤ B)
      (d : ℕ) {s : ℂ} (_ : ‖s‖ ≤ A),
      ∃ p q : ℝ[X], p.degree < (d + 1 : ℕ) ∧ q.degree < (d + 1 : ℕ) ∧
        ∀ t ∈ Icc (1 : ℝ) 2,
          R.readout () () (f (t : ℂ) * (t : ℂ) ^ (-s - 1) -
              (((p.eval t : ℝ) : ℂ) + ((q.eval t : ℝ) : ℂ) * I)) ≤
            B * Real.exp ((A + 1) * (Real.log (5 / 2) + Real.pi)) * (1 / 2 : ℝ) ^ d

private theorem polynomial_rejected : ¬ polynomialArena.Law oneReadout := by
  intro h
  have hf : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ))
      (closedBall (((3 / 2 : ℝ) : ℂ)) 1) := differentiableOn_const _
  have hb : ∀ z ∈ sphere (((3 / 2 : ℝ) : ℂ)) 1, ‖(0 : ℂ)‖ ≤ (0 : ℝ) := by simp
  obtain ⟨p, q, hp, hq, hres⟩ :=
    @h (fun _ => 0) 0 0 hf hb 0 0 (by norm_num)
  have hc := hres 1 (by norm_num)
  norm_num [oneReadout, realize] at hc

def polynomialFamily :
    Registration polynomialArena (type_of% @exists_cpow_polynomial_approximation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_cpow_polynomial_approximation, oneReadout, polynomial_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    polynomialArena.Law actual oneReadout polynomial_rejected
  dependence := dependence

def polynomialAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_cpow_polynomial_approximation) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.CauchyPolynomialApproximation.exists_cpow_polynomial_approximation.audit
  realizationName := `Reg.D5.S3.Analytic.CauchyPolynomialApproximation.polynomialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨polynomialArena⟩
  objectArena := .source ⟨polynomialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source polynomialArena ⟨polynomialFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.CauchyPolynomialApproximation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.CauchyPolynomialApproximation
