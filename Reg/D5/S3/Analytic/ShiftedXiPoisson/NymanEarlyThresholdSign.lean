import D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The observed family is the derivative sequence of the actual residual for the upper block. -/

set_option autoImplicit false

open LeanInformationAudit Polynomial Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign (early_threshold_derivative_pos endpoint_block_has_early_threshold)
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

private def endpointResidual (e x : ℝ) : ℝ := residual ({1, 1-e^2} : Finset ℝ) x

private theorem pair_residual {b : ℝ} (hb : 1 ≠ b) (x : ℝ) :
    residual ({1, b} : Finset ℝ) x =
      (kernel x - (kernel 1 * ((1-b)⁻¹ * (x-b)) + kernel b * ((b-1)⁻¹ * (x-1)))) /
        ((x-1)*(x-b)) := by
  classical
  have hb' : (1 : ℝ) ∉ ({b} : Finset ℝ) := by simpa only [Finset.mem_singleton] using hb
  unfold _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.residual
  rw [Lagrange.interpolate_apply, Finset.sum_insert hb', Finset.sum_singleton,
    Lagrange.basis_pair_left hb, Lagrange.basis_pair_right hb,
    Lagrange.eval_nodal, Finset.prod_insert hb', Finset.prod_singleton]
  simp only [Lagrange.basisDivisor, id_eq, eval_add, eval_mul, eval_C, eval_sub, eval_X]

private theorem kernel_at_square_root {s x : ℝ} (hs : 0 ≤ s) (hx : x ∈ Ioc 0 1)
    (h : 1-x = s^2) :
    kernel x = (1+s)^2/x^2 := by
  rw [kernel_formula hx, h, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]

private abbrev endpointSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℕ → ℝ → ℝ)

private def endpointActual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ e j x => iteratedDeriv j (endpointResidual e) x)
    (fun e => nomatch e)

private def constantOne : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ _ _ => 1) (fun e => nomatch e)

private def endpointArena : Arena where
  signature := endpointSignature
  Law R := ∀ {e : ℝ}, 0 < e → e ≤ 1/2048 →
    let D := R.readout () () e
    ∃ z ∈ Ioo e (1/2 : ℝ), D 2 z = 0

private theorem endpoint_rejected : ¬ endpointArena.Law constantOne := by
  intro h
  obtain ⟨_, _, h1⟩ := h (e := 1/2048) (by norm_num) le_rfl
  change (1 : ℝ) = 0 at h1
  norm_num at h1

private theorem endpoint_dependence : ObservationalDependence endpointSignature endpointActual := by
  intro _
  refine ⟨(), 1/2, 1/4, ?_⟩
  intro h
  have heq := congrFun (congrFun h 0) (7 / 16 : ℝ)
  change iteratedDeriv 0 (endpointResidual (1/2)) (7/16) =
    iteratedDeriv 0 (endpointResidual (1/4)) (7/16) at heq
  simp only [iteratedDeriv_zero, endpointResidual] at heq
  rw [pair_residual (by norm_num), pair_residual (by norm_num)] at heq
  have h1 : kernel 1 = 1 := by
    rw [kernel_at_square_root (s := 0) (by norm_num) ⟨by norm_num, le_rfl⟩ (by norm_num)]
    norm_num
  have h2 : kernel (7/16 : ℝ) = 16 := by
    rw [kernel_at_square_root (s := 3/4) (by norm_num) (by constructor <;> norm_num) (by norm_num)]
    norm_num
  have hb : kernel (1 - (1/2 : ℝ)^2) = 4 := by
    rw [kernel_at_square_root (s := 1/2) (by norm_num) (by constructor <;> norm_num) (by norm_num)]
    norm_num
  have hc : kernel (1 - (1/4 : ℝ)^2) = 16/9 := by
    rw [kernel_at_square_root (s := 1/4) (by norm_num) (by constructor <;> norm_num) (by norm_num)]
    norm_num
  rw [h1, h2, hb, hc] at heq
  norm_num at heq

def endpointFamily : Registration endpointArena (type_of% @endpoint_block_has_early_threshold) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨@endpoint_block_has_early_threshold, constantOne, endpoint_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity endpointArena.Law endpointActual
    constantOne endpoint_rejected
  dependence := endpoint_dependence

def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_block_has_early_threshold) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign.endpointAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature endpointActual.readout endpointActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
