import D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The first-order coefficient depends on the sampling measure. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient

open _root_.D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient
open _root_.D5.S3.Analytic.OriginalHalfBinomialIntegral (b)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Scattering.FiniteScatteringCascade
open _root_.D5.S3.Analytic.ShiftedXiPoisson.ShiftedPoissonSemigroup (xiReading_eq_zero_iff_nontrivial)
open _root_.D5.S3.Zeros.ActualZeroGeometry
open _root_.D5.S3.Zeros.CompletedZeta
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualData)
open _root_.D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open Complex LeanInformationAudit MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => NNReal)
    (fun _ => Measure ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ a => cauchyMeasure 0 a) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => Measure.dirac (-(actualData.zero 0).im)) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (a : ℝ≥0), 0 < a →
    Tendsto (fun ε : ℝ => ε⁻¹ *
      (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) ((t : ℂ) + ε * I)‖ ^ 2
        ∂R.readout () () a))
      (𝓝[>] (0 : ℝ))
      (𝓝 (4 * Real.pi * ∑' n : ℕ, (actualData.multiplicity n : ℝ) *
        (1 - b (actualData.multiplicity n)) * cauchyPDFReal 0 a (actualData.gamma n).re))

private theorem scattering_at_zero_ordinate (ε : ℝ) :
    shiftedXiScattering (ε : ℂ) ((-(actualData.zero 0).im : ℝ) + ε * I) = 0 := by
  have hline := rh_iff_nontrivial_zeros_on_line.mp riemannHypothesis _
    (zetaZeroData_isNontrivial 0)
  have hroot : xiReading (actualData.zero 0) = 0 :=
    (xiReading_eq_zero_iff_nontrivial _).mpr (zetaZeroData_isNontrivial 0)
  have hnum : (1 / 2 : ℂ) - (ε : ℂ) -
      I * ((-(actualData.zero 0).im : ℝ) + ε * I) = actualData.zero 0 := by
    apply Complex.ext
    · simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
        Complex.mul_im, hline]
    · simp [Complex.sub_im, Complex.add_re, Complex.mul_im, Complex.mul_re]
  rw [shiftedXiScattering, hnum, hroot, zero_div]

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hbad := h 1 one_pos
  simp only [rejected, realize, integral_dirac, scattering_at_zero_ordinate,
    sub_zero, norm_one, one_pow, mul_one] at hbad
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_inv_nhdsGT_zero _ hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrArg (fun μ : Measure ℝ => μ {0}) h
  change cauchyMeasure 0 0 {0} = cauchyMeasure 0 1 {0} at he
  rw [cauchyMeasure_zero_scale, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    withDensity_apply _ (measurableSet_singleton (0 : ℝ))] at he
  simp at he

def evidence : Registration arena (type_of% @shifted_xi_interior_energy_first_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shifted_xi_interior_energy_first_order, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_xi_interior_energy_first_order) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient.shifted_xi_interior_energy_first_order.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => cauchyMeasure 0 a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient
