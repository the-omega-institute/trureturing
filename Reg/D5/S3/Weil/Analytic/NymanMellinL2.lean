import D5.S3.Weil.Analytic.NymanMellinL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The critical-line norm comparison observes the squared half-line norm. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Analytic.NymanMellinL2

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
  (Carrier target target_coe_ae target_norm_sq)
open _root_.D5.S3.Weil.Analytic.NymanMellinL2 (mellin_critical_norm_sq)
open LeanInformationAudit MeasureTheory Set

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Carrier (fun _ => Carrier) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ f => ‖f‖ ^ 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ f : Carrier, MellinConvergent (f : ℝ → ℂ) (1 / 2 : ℂ) →
    (∫ ξ : ℝ, ‖mellin (f : ℝ → ℂ)
      ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)‖ ^ 2) = R.readout () f f

private theorem target_converges : MellinConvergent (target : ℝ → ℂ) (1 / 2 : ℂ) := by
  change Integrable (fun x : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) - 1) • target x) positiveMeasure
  have hreal : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
  have hcomplex : IntegrableOn (fun x : ℝ => ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (Ioo (0 : ℝ) 1) := Complex.ofRealCLM.integrable_comp hreal
  have hw := (integrable_indicator_iff (μ := (volume : Measure ℝ)) measurableSet_Ioo).2 hcomplex
  apply (hw.mono_measure Measure.restrict_le_self).congr
  filter_upwards [target_coe_ae] with x hx
  rw [hx]
  by_cases h : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul, mul_one,
      Complex.ofReal_cpow h.1.le]
    congr 1
    push_cast
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have ht := h target target_converges
  rw [mellin_critical_norm_sq target target_converges, target_norm_sq] at ht
  exact one_ne_zero ht

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨target, 0, target, ?_⟩
  change ‖(0 : Carrier)‖ ^ 2 ≠ ‖target‖ ^ 2
  simp [target_norm_sq]

def family : Registration arena (type_of% @mellin_critical_norm_sq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨mellin_critical_norm_sq, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mellin_critical_norm_sq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanMellinL2.mellin_critical_norm_sq.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanMellinL2.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => ‖f‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanMellinL2
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Analytic.NymanMellinL2
