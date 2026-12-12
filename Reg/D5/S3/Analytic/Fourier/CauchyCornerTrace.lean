import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCornerTrace
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the logarithmic rectangular trace-norm bound. -/

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.Analytic.Fourier.CauchyCornerTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory NullConeGravity HilbertSchmidt
open scoped ENNReal

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerTrace

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p R =>
    1 / Real.sqrt 2 * Real.sqrt (Real.log (1 + 2 * p.2 / p.1) * Real.log (1 + 2 * R / p.1)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ (a L R : ℝ), 0 < a → 0 ≤ L → 0 ≤ R →
    ∃ (hK : MemLp (cornerKernel a L R) 2 ((volume : Measure ℝ).prod volume))
      (hT : IsTraceClass (integralKernelOp volume (cornerKernel a L R) hK)),
      traceNorm (integralKernelOp volume (cornerKernel a L R) hK) hT ≤ V.readout () ⟨a, L⟩ R

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hK, hT, hbad⟩ := h 1 1 1 zero_lt_one zero_le_one zero_le_one
  change traceNorm (integralKernelOp volume (cornerKernel 1 1 1) hK) hT ≤ -1 at hbad
  have hn := traceNorm_nonneg _ hT
  linarith

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change 1 / Real.sqrt 2 * Real.sqrt (Real.log (1 + 2 * 1 / 1) * Real.log (1 + 2 * 0 / 1)) ≠
    1 / Real.sqrt 2 * Real.sqrt (Real.log (1 + 2 * 1 / 1) * Real.log (1 + 2 * 1 / 1))
  have hlog : 0 < Real.log (1 + 2 * 1 / 1) := Real.log_pos (by norm_num)
  rw [show (1 : ℝ) + 2 * 0 / 1 = 1 by norm_num, Real.log_one, mul_zero, Real.sqrt_zero, mul_zero]
  exact ne_of_lt (mul_pos (one_div_pos.mpr (Real.sqrt_pos.2 (by norm_num)))
    (Real.sqrt_pos.2 (mul_pos hlog hlog)))

def evidence : Registration arena (type_of% cauchy_corner_trace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_trace, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_trace (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTrace.cauchy_corner_trace.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTrace.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p R =>
    1 / Real.sqrt 2 * Real.sqrt (Real.log (1 + 2 * p.2 / p.1) * Real.log (1 + 2 * R / p.1)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTrace
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTrace
