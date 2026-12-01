import D5.S3.Weil.Analytic.NymanRieszHalflineRate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The squared error bound observes the cutoff power X^(-2b). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Analytic.NymanRieszHalflineRate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Analytic.NymanRieszHalflineRate (halfline_rate_fixed_damping weighted infinite)
open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ b X => X ^ (-2 * b)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {e b : ℝ}, e ≤ 1 / 4 → 0 < b → b < e →
    MemLp (infinite e) 2 positiveMeasure ∧ ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 < X →
      MemLp (weighted e X) 2 positiveMeasure ∧
      Integrable (fun x => ‖infinite e x - weighted e X x‖ ^ 2) positiveMeasure ∧
      (∫ x in Ioi (0 : ℝ), ‖infinite e x - weighted e X x‖ ^ 2) ≤ K * R.readout () b X

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, K, hK, hbound⟩ := h (e := 1 / 4) (b := 1 / 8)
    le_rfl (by norm_num) (by norm_num)
  have hcase := (hbound 1 zero_lt_one).2.2
  have hnonneg : (0 : ℝ) ≤ K * (-1) :=
    (integral_nonneg fun _ => sq_nonneg _).trans hcase
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1 / 8, 2, 3, ?_⟩
  change (2 : ℝ) ^ (-2 * (1 / 8 : ℝ)) ≠ (3 : ℝ) ^ (-2 * (1 / 8 : ℝ))
  exact ne_of_gt (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num))

def family : Registration arena (type_of% @halfline_rate_fixed_damping) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@halfline_rate_fixed_damping, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halfline_rate_fixed_damping) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanRieszHalflineRate.halfline_rate_fixed_damping.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanRieszHalflineRate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ b X => X ^ (-2 * b)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanRieszHalflineRate
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body",
        "arg", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Analytic.NymanRieszHalflineRate
