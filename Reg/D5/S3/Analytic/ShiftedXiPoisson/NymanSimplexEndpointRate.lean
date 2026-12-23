import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint

/-! The fourth exponent is the state of the tetrahedral average. A constant unit
readout grows after multiplication by the endpoint parameter and violates the bound. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate
  (tetrahedronAverage_endpoint_rate tetrahedronAverage_endpoint_second_order)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (simplexExp triangle)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint
  (endpointSignature actual constantOne actual_dependence)
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (unitSimplexIntegral)

private def rateArena : Arena where
  signature := endpointSignature
  Law R := ∀ α β γ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam →
    |lam * R.readout () ⟨α, β, γ⟩ lam / 3 -
      2 * (∫ u in triangle, simplexExp α β γ u)| ≤ C / (1 + lam)

private theorem rate_constant_one_rejected : ¬ rateArena.Law constantOne := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 0 0 0
  let lam := 3 * (C + 2)
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have h : |lam / 3 - 1| ≤ C / (1 + lam) := by
    simpa [constantOne, realize, unitSimplexIntegral] using hbound lam hlam
  have hquot : C / (1 + lam) ≤ C := by
    apply (div_le_iff₀ (show 0 < 1 + lam by positivity)).2
    nlinarith [mul_nonneg hC hlam]
  rw [abs_of_nonneg (by dsimp [lam]; linarith)] at h
  have hle := h.trans hquot
  dsimp [lam] at hle
  linarith

def rateFamily : Registration rateArena (type_of% @tetrahedronAverage_endpoint_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tetrahedronAverage_endpoint_rate, constantOne, rate_constant_one_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity rateArena.Law actual
    constantOne rate_constant_one_rejected
  dependence := actual_dependence

def rateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tetrahedronAverage_endpoint_rate) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate.rateAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate.rateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rateArena⟩
  objectArena := .source ⟨rateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rateArena ⟨rateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "body", "fn",
        "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def secondOrderArena : Arena where
  signature := endpointSignature
  Law R := ∀ α β γ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam →
    |lam * R.readout () ⟨α, β, γ⟩ lam / 3 -
      2 * (∫ u in triangle, simplexExp α β γ u) +
      (2 * (∫ t in Set.Icc (0 : ℝ) 1, Real.exp (t * α + (1 - t) * β)) +
        γ * (2 * (∫ u in triangle, simplexExp α β γ u))) /
        (1 + lam)| ≤ C / (1 + lam)^2

private theorem secondOrder_constant_one_rejected : ¬ secondOrderArena.Law constantOne := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 0 0 0
  let lam := 3 * (C + 2)
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have hcorrected : |lam / 3 - 1 + 2 / (1 + lam)| ≤ C / (1 + lam)^2 := by
    simpa [constantOne, realize, unitSimplexIntegral] using hbound lam hlam
  have hscale : 1 ≤ (1 + lam)^2 := by nlinarith [sq_nonneg lam]
  have hquot : C / (1 + lam)^2 ≤ C := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hscale)).2
    simpa using mul_le_mul_of_nonneg_left hscale hC
  have hle := (le_abs_self _).trans (hcorrected.trans hquot)
  have hpositive : 0 ≤ 2 / (1 + lam) := by positivity
  dsimp [lam] at hle hpositive
  linarith

def secondOrderFamily :
    Registration secondOrderArena (type_of% @tetrahedronAverage_endpoint_second_order) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@tetrahedronAverage_endpoint_second_order, constantOne, secondOrder_constant_one_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity secondOrderArena.Law
    actual constantOne secondOrder_constant_one_rejected
  dependence := actual_dependence

def secondOrderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tetrahedronAverage_endpoint_second_order) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate.secondOrderAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate.secondOrderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨secondOrderArena⟩
  objectArena := .source ⟨secondOrderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source secondOrderArena ⟨secondOrderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "body", "fn",
        "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate
