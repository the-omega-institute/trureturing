import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the continued Cauchy diagonal. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.CauchyEndpointDiagonal

open _root_.D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundMoment (continuedCauchy)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Real Filter Set Asymptotics
open scoped Topology

private abbrev ScalarObservation (P : Type) :=
  _root_.Reg.Support.SingleDependentReadout.signature P (fun _ => ℝ) (fun _ => ℝ)

private def observe {P : Type} (f : P → ℝ → ℝ) : Realization (ScalarObservation P) :=
  realize (ScalarObservation P) (fun _ p x => f p x) (fun e => nomatch e)

private theorem shift_rejected {a b : ℝ} (h : a = b) : a + 1 ≠ b := by linarith

private theorem endpoint_dependence : diagonalIntegral 1 0 0 ≠ diagonalIntegral 1 2 0 := by
  have hz : diagonalIntegral 1 0 0 = 0 := by simp [diagonalIntegral]
  have h₂ := diagonalIntegral_zero (N := 1) (m := 2) (by norm_num) (by norm_num)
  norm_num at h₂
  rw [hz, h₂]
  have hp : 0 < log 2 := log_pos (by norm_num)
  positivity

private abbrev shiftedSignature := ScalarObservation (Σ _ : ℝ, ℝ)

private def kernel (p : Σ _ : ℝ, ℝ) (u : ℝ) : ℝ := continuedCauchy p.1 (p.1 - p.2) u u

def kernelArena : Arena where
  signature := shiftedSignature
  Law V := ∀ {N δ u : ℝ}, 0 ≤ δ → δ < N → 0 < u →
    V.readout () ⟨N, δ⟩ u = log ((2 * N + u - δ) / (u + δ)) / (2 * N - 2 * δ)

private theorem kernel_shift_fails : ¬ kernelArena.Law (observe fun p u => kernel p u + 1) := by
  intro h
  exact shift_rejected (continuedCauchy_diag_eq_log (N := 1) (δ := 0) (u := 2)
    (by norm_num) (by norm_num) (by norm_num))
    (h (N := 1) (δ := 0) (u := 2) (by norm_num) (by norm_num) (by norm_num))

def kernelEvidence : Registration kernelArena (type_of% @continuedCauchy_diag_eq_log) where
  actual := observe kernel
  bridge := Iff.rfl
  variation := ⟨@continuedCauchy_diag_eq_log, observe fun p u => kernel p u + 1,
    kernel_shift_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    kernelArena.Law (observe kernel) (observe fun p u => kernel p u + 1) kernel_shift_fails
  dependence := by
    intro _
    refine ⟨⟨1, 0⟩, (2 : ℝ), (4 : ℝ), ?_⟩
    change continuedCauchy 1 (1 - 0) 2 2 ≠ continuedCauchy 1 (1 - 0) 4 4
    rw [continuedCauchy_diag_eq_log (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) (by norm_num),
      continuedCauchy_diag_eq_log (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) (by norm_num)]
    norm_num
    exact (strictMonoOn_log (by norm_num) (by norm_num)
      (by norm_num : (3 / 2 : ℝ) < 2)).ne'

def kernelAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchy_diag_eq_log) (Realization shiftedSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyEndpointDiagonal.continuedCauchy_diag_eq_log.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyEndpointDiagonal.kernelEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨kernelArena⟩
  objectArena := .source ⟨kernelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source kernelArena ⟨kernelEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shiftedSignature (fun _ p u => continuedCauchy p.1 (p.1 - p.2) u u)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def integral (p : Σ _ : ℝ, ℝ) (m : ℝ) : ℝ := diagonalIntegral p.1 m p.2

def integralArena : Arena where
  signature := shiftedSignature
  Law V := ∀ {N δ m : ℝ}, 0 < m → 0 ≤ δ → δ < N →
    V.readout () ⟨N, δ⟩ m =
      ((m + (2 * N - δ)) * log (m + (2 * N - δ)) -
        (2 * N - δ) * log (2 * N - δ) - ((m + δ) * log (m + δ) - δ * log δ)) /
          (2 * N - 2 * δ)

private theorem integral_shift_fails :
    ¬ integralArena.Law (observe fun p m => integral p m + 1) := by
  intro h
  exact shift_rejected (diagonalIntegral_eq (N := 1) (m := 2) (δ := 0)
    (by norm_num) (by norm_num) (by norm_num))
    (h (N := 1) (m := 2) (δ := 0) (by norm_num) (by norm_num) (by norm_num))

def integralEvidence : Registration integralArena (type_of% @diagonalIntegral_eq) where
  actual := observe integral
  bridge := Iff.rfl
  variation := ⟨@diagonalIntegral_eq, observe fun p m => integral p m + 1, integral_shift_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    integralArena.Law (observe integral) (observe fun p m => integral p m + 1) integral_shift_fails
  dependence := fun _ => ⟨⟨1, 0⟩, (0 : ℝ), (2 : ℝ), endpoint_dependence⟩

def integralAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonalIntegral_eq) (Realization shiftedSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyEndpointDiagonal.diagonalIntegral_eq.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyEndpointDiagonal.integralEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨integralArena⟩
  objectArena := .source ⟨integralArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source integralArena ⟨integralEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shiftedSignature (fun _ p m => diagonalIntegral p.1 m p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev endpointSignature := ScalarObservation ℝ

private def endpoint (N m : ℝ) : ℝ := diagonalIntegral N m 0

def endpointArena : Arena where
  signature := endpointSignature
  Law V := ∀ {N m : ℝ}, 0 < N → 0 < m →
    V.readout () N m =
      (m * log (1 + 2 * N / m) + 2 * N * log (1 + m / (2 * N))) / (2 * N)

private theorem endpoint_shift_fails :
    ¬ endpointArena.Law (observe fun N m => endpoint N m + 1) := by
  intro h
  exact shift_rejected (diagonalIntegral_zero (N := 1) (m := 2) (by norm_num) (by norm_num))
    (h (N := 1) (m := 2) (by norm_num) (by norm_num))

def endpointEvidence : Registration endpointArena (type_of% @diagonalIntegral_zero) where
  actual := observe endpoint
  bridge := Iff.rfl
  variation := ⟨@diagonalIntegral_zero, observe fun N m => endpoint N m + 1, endpoint_shift_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity endpointArena.Law
    (observe endpoint) (observe fun N m => endpoint N m + 1) endpoint_shift_fails
  dependence := fun _ => ⟨(1 : ℝ), (0 : ℝ), (2 : ℝ), endpoint_dependence⟩

def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonalIntegral_zero) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyEndpointDiagonal.diagonalIntegral_zero.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyEndpointDiagonal.endpointEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ N m => diagonalIntegral N m 0)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lossArena : Arena where
  signature := endpointSignature
  Law V := ∀ {N m : ℝ}, 0 < N → 0 < m →
    let d := 2 * N
    let I0 := m * log (1 + d / m) + d * log (1 + m / d)
    (fun δ : ℝ => V.readout () N m - diagonalIntegral N m δ -
      (δ * log (N / δ) / d +
        δ * ((1 + log (m / N) + log (1 + m / d)) / d - 2 * I0 / d ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun δ => δ ^ 2 * (1 + log (N / δ)))

private theorem remainder_tendsto_zero :
    Tendsto (fun δ : ℝ => δ ^ 2 * (1 + log (1 / δ))) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hupper : Tendsto (fun δ : ℝ => δ ^ 2 + δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.pow 2).add hid
  refine squeeze_zero_norm' ?_ hupper
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδ₁
  have hδ' : 0 < δ := hδ
  have h₁ : 1 ≤ 1 / δ := (le_div_iff₀ hδ').2 (by simpa using hδ₁.le)
  have h₂ := Real.log_le_self (zero_le_one.trans h₁)
  have hlog : 0 ≤ log (1 / δ) := log_nonneg h₁
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 * (1 + log (1 / δ)))]
  calc
    _ ≤ δ ^ 2 * (1 + 1 / δ) := by gcongr
    _ = _ := by
      field_simp [hδ'.ne']

private theorem loss_shift_fails :
    ¬ lossArena.Law (observe fun N m => endpoint N m + 1) := by
  intro h
  have hActual := (diagonalIntegral_loss_isBigO (N := 1) (m := 2)
    (by norm_num) (by norm_num)).trans_tendsto remainder_tendsto_zero
  have hShift := (h (N := 1) (m := 2) (by norm_num) (by norm_num)).trans_tendsto
    remainder_tendsto_zero
  have heq := tendsto_nhds_unique hShift ((hActual.add_const 1).congr fun δ => by
    change _ = (endpoint 1 2 + 1) - _ - _
    dsimp [endpoint]
    ring)
  norm_num at heq

def lossEvidence : Registration lossArena (type_of% @diagonalIntegral_loss_isBigO) where
  actual := observe endpoint
  bridge := Iff.rfl
  variation := ⟨@diagonalIntegral_loss_isBigO, observe fun N m => endpoint N m + 1,
    loss_shift_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity lossArena.Law
    (observe endpoint) (observe fun N m => endpoint N m + 1) loss_shift_fails
  dependence := fun _ => ⟨(1 : ℝ), (0 : ℝ), (2 : ℝ), endpoint_dependence⟩

def lossAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonalIntegral_loss_isBigO) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyEndpointDiagonal.diagonalIntegral_loss_isBigO.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyEndpointDiagonal.lossEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨lossArena⟩
  objectArena := .source ⟨lossArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lossArena ⟨lossEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ N m => diagonalIntegral N m 0)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg",
      "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
