import D5.S3.Analytic.Fourier.CauchyCornerTailZero
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the exact Cauchy tail trace norm at zero. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail (tailKernel)
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTailZero (cauchy_corner_tail_zero_trace_norm)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerTailZero

local notation "vol" => (volume : Measure ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ m N => Real.log (Real.sqrt (1 + m / N) + Real.sqrt (m / N)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (m N : ℝ), 0 ≤ m → 0 < N →
    ∃ (hK : MemLp (tailKernel 0 m (Ioi N)) 2 (Measure.prod vol vol))
      (hD : IsTraceClass (integralKernelOp vol (tailKernel 0 m (Ioi N)) hK)),
      traceNorm (integralKernelOp vol (tailKernel 0 m (Ioi N)) hK) hD = R.readout () m N

private theorem source_equivalence :
    (type_of% cauchy_corner_tail_zero_trace_norm) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hK, hD, hbad⟩ := h 0 1 le_rfl zero_lt_one
  change traceNorm (integralKernelOp vol (tailKernel 0 0 (Ioi 1)) hK) hD = -1 at hbad
  linarith only [traceNorm_nonneg _ hD, hbad]

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 1, 4, ?_⟩
  change Real.log (Real.sqrt (1 + (1 : ℝ) / 1) + Real.sqrt (1 / 1)) ≠
    Real.log (Real.sqrt (1 + 1 / 4) + Real.sqrt (1 / 4))
  apply ne_of_gt
  apply Real.log_lt_log (by positivity)
  exact add_lt_add (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

def family : Registration arena (type_of% cauchy_corner_tail_zero_trace_norm) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp cauchy_corner_tail_zero_trace_norm, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_tail_zero_trace_norm (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTailZero.traceNorm.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTailZero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ m N => Real.log (Real.sqrt (1 + m / N) + Real.sqrt (m / N))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTailZero
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTailZero
