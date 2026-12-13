import D5.S3.Analytic.Fourier.CauchyCornerTailContinuity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the full trace-norm bound for two real regularizers. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail (tailKernel)
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTailContinuity
  (cauchy_corner_tail_regularizer_trace_norm)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerTailContinuity

local notation "vol" => (volume : Measure ℝ)
local notation "tailK(" a "," m "," N ")" => tailKernel a m (Ioi N)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p N =>
    |p.1 - p.2.1| / (2 * N) * Real.sqrt (2 * p.2.2 / (N + 2 * p.2.2))) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (a c m N : ℝ), 0 ≤ m → 0 < N →
    ∃ (hA : MemLp (tailK(a,m,N)) 2 (Measure.prod vol vol))
      (hC : MemLp (tailK(c,m,N)) 2 (Measure.prod vol vol))
      (_ : IsTraceClass (integralKernelOp vol (tailK(a,m,N)) hA))
      (_ : IsTraceClass (integralKernelOp vol (tailK(c,m,N)) hC))
      (hD : IsTraceClass (integralKernelOp vol (tailK(a,m,N)) hA -
        integralKernelOp vol (tailK(c,m,N)) hC)),
      traceNorm (integralKernelOp vol (tailK(a,m,N)) hA -
        integralKernelOp vol (tailK(c,m,N)) hC) hD ≤ R.readout () ⟨a, c, m⟩ N

private theorem source_equivalence :
    (type_of% cauchy_corner_tail_regularizer_trace_norm) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hA, hC, _, _, hD, hbad⟩ := h 0 0 0 1 le_rfl zero_lt_one
  change traceNorm (integralKernelOp vol (tailK(0,0,1)) hA -
    integralKernelOp vol (tailK(0,0,1)) hC) hD ≤ -1 at hbad
  linarith only [traceNorm_nonneg _ hD, hbad]

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 0, 1⟩, 2, 6, ?_⟩
  change |(1 : ℝ) - 0| / (2 * 2) * Real.sqrt (2 * 1 / (2 + 2 * 1)) ≠
    |(1 : ℝ) - 0| / (2 * 6) * Real.sqrt (2 * 1 / (6 + 2 * 1))
  apply ne_of_gt
  have hroot : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (1 / 2) :=
    Real.sqrt_le_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  norm_num at hroot hpos ⊢
  nlinarith

def family : Registration arena (type_of% cauchy_corner_tail_regularizer_trace_norm) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp cauchy_corner_tail_regularizer_trace_norm,
    rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_tail_regularizer_trace_norm (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCornerTailContinuity.regularizerTraceNorm.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTailContinuity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p N =>
    |p.1 - p.2.1| / (2 * N) * Real.sqrt (2 * p.2.2 / (N + 2 * p.2.2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTailContinuity
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTailContinuity
