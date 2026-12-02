import D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The Poisson mean reads the real part at the chosen height. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy

open _root_.D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy (cauchy_poisson_energy)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Complex LeanInformationAudit MeasureTheory ProbabilityTheory Set

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℂ → ℂ) (fun _ => NNReal) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ f a => (f (I * (a : ℝ))).re) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (a : NNReal), 0 < a → ∀ {f : ℂ → ℂ},
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
    ContinuousOn f {z : ℂ | 0 ≤ z.im} →
    (∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ 1) →
    (∫ t : ℝ, ‖1 - f (t : ℂ)‖ ^ 2 ∂cauchyMeasure 0 a) =
      2 * (1 - R.readout () f a) -
        (∫ t : ℝ, (1 - ‖f (t : ℂ)‖ ^ 2) ∂cauchyMeasure 0 a)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 1 zero_lt_one (f := fun _ => (1 : ℂ))
    (differentiableOn_const 1) continuousOn_const (by simp)
  norm_num [rejected, realize] at hb

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fun z : ℂ => (z.im : ℂ), 1, 2, ?_⟩
  norm_num [actual, realize, Complex.mul_im]

def family : Registration arena (type_of% @cauchy_poisson_energy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cauchy_poisson_energy, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cauchy_poisson_energy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy.cauchy_poisson_energy.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f a => (f (I * (a : ℝ))).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy
