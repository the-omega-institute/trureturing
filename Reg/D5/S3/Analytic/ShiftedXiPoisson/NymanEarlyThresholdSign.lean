import D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The observed family is the derivative sequence of the actual residual for the upper block. -/

set_option autoImplicit false

open LeanInformationAudit Polynomial Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign (early_threshold_derivative_pos)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock (residual)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel kernel_formula)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset ℝ)
    (fun _ => ℕ → ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ B j x => iteratedDeriv j (residual B) x) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (B : Finset ℝ) (k : ℕ) {z : ℝ},
    z ∈ Ioc 0 (1/2 : ℝ) → (∀ b ∈ B, z < b ∧ b ≤ 1) → Even (B.card + k) →
    let D := R.readout () () B
    D k z = 0 → 0 < D (k+2) z

private theorem rejected_law : ¬ arena.Law zeroReadout := by
  intro h
  have hz : (1/2 : ℝ) ∈ Ioc 0 (1/2 : ℝ) := ⟨by norm_num, le_rfl⟩
  have hB : ∀ b ∈ (∅ : Finset ℝ), (1/2 : ℝ) < b ∧ b ≤ 1 := by simp
  have hEven : Even ((∅ : Finset ℝ).card + 2) := by exact ⟨1, rfl⟩
  exact lt_irrefl (0 : ℝ) (h ∅ 2 hz hB hEven rfl)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ∅, {1}, ?_⟩
  intro heq
  have h := congrFun (congrFun heq 0) (1/2 : ℝ)
  change iteratedDeriv 0 (residual (∅ : Finset ℝ)) (1/2) =
    iteratedDeriv 0 (residual ({1} : Finset ℝ)) (1/2) at h
  have hk : kernel 1 = 1 := by
    rw [kernel_formula ⟨zero_lt_one, le_rfl⟩]
    norm_num
  have hkHalf : 4 ≤ kernel (1/2 : ℝ) := by
    rw [kernel_formula (show (1/2 : ℝ) ∈ Ioc 0 1 by constructor <;> norm_num)]
    apply (le_div_iff₀ (by norm_num : 0 < (1/2 : ℝ)^2)).2
    have hs := Real.sqrt_nonneg (1 - (1/2 : ℝ))
    nlinarith [sq_nonneg (Real.sqrt (1 - (1/2 : ℝ)))]
  simp only [iteratedDeriv_zero,
    _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.residual,
    Lagrange.interpolate_empty, Lagrange.interpolate_singleton, Lagrange.nodal, Finset.prod_empty,
    Finset.prod_singleton, eval_one, eval_zero, id_eq, eval_C, eval_sub, eval_X, sub_zero, div_one,
    hk] at h
  norm_num at h
  nlinarith

def family : Registration arena (type_of% @early_threshold_derivative_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@early_threshold_derivative_pos, zeroReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@early_threshold_derivative_pos) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
