import D5.S3.Weil.Analytic.NymanContinuousRieszRate
import Reg.D5.S3.Weil.Analytic.NymanRieszHalflineRate

/-! The uniform squared Riesz error reads the cutoff power. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Analytic.NymanContinuousRieszRate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Analytic.NymanRieszHalflineRate (weighted infinite)
open _root_.D5.S3.Weil.Analytic.NymanContinuousRieszRate
open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)


open NymanRieszHalflineRate (signature actual rejected dependence)

private def arena : Arena where
  signature := signature
  Law R := ∀ {e b : ℝ}, e ≤ 1 / 4 → 0 < b → b < e →
    ∃ K : ℝ, 0 < K ∧ ∀ weight : ℝ, 0 ≤ weight → weight ≤ 1 →
      MemLp (fun x : ℝ => ((x ^ (weight * e) : ℝ) : ℂ) * infinite e x) 2 positiveMeasure ∧
      ∀ cutoff : ℝ, 0 < cutoff →
        MemLp (fun x : ℝ => ((x ^ (weight * e) : ℝ) : ℂ) * weighted e cutoff x) 2 positiveMeasure ∧
        (∫ x in Ioi (0 : ℝ), ‖((x ^ (weight * e) : ℝ) : ℂ) *
            (infinite e x - weighted e cutoff x)‖ ^ 2) ≤ K * R.readout () b cutoff

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨K, hK, hbound⟩ := h (e := 1 / 4) (b := 1 / 8)
    le_rfl (by norm_num) (by norm_num)
  have hcase := ((hbound 0 (by simp) zero_le_one).2 1 zero_lt_one).2
  have hnonneg : (0 : ℝ) ≤ K * (-1) :=
    (integral_nonneg fun _ => sq_nonneg _).trans hcase
  linarith

def family : Registration arena (type_of% @halfline_rate_continuous_weight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@halfline_rate_continuous_weight, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halfline_rate_continuous_weight) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanContinuousRieszRate.halfline_rate_continuous_weight.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanContinuousRieszRate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanContinuousRieszRate
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "body", "body", "arg", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Analytic.NymanContinuousRieszRate
