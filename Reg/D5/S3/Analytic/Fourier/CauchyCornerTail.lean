import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCornerTail
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the tail trace-norm estimate. -/

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory NullConeGravity HilbertSchmidt Set
open scoped ENNReal

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerTail

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p N => Real.sqrt Real.pi * Real.sqrt (p.2 / (p.1 + N)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ (a m N : ℝ) (J : Set ℝ), 0 < a → 0 ≤ m → 0 ≤ N →
    MeasurableSet J → J ⊆ Ioi N →
      ∃ (hK : MemLp (tailKernel a m J) 2 ((volume : Measure ℝ).prod volume))
        (hT : IsTraceClass (integralKernelOp volume (tailKernel a m J) hK)),
        traceNorm (integralKernelOp volume (tailKernel a m J) hK) hT ≤ V.readout () ⟨a, m⟩ N

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hK, hT, hbad⟩ := h 1 1 0 (Ioi 0) zero_lt_one zero_le_one le_rfl measurableSet_Ioi
    Subset.rfl
  change traceNorm (integralKernelOp volume (tailKernel 1 1 (Ioi 0)) hK) hT ≤ -1 at hbad
  exact (not_le_of_gt (lt_of_lt_of_le (by norm_num) (traceNorm_nonneg _ hT))) hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change Real.sqrt Real.pi * Real.sqrt (1 / (1 + 0)) ≠
    Real.sqrt Real.pi * Real.sqrt (1 / (1 + 1))
  have h : (1 : ℝ) / (1 + 1) < 1 / (1 + 0) := by norm_num
  exact ne_of_gt (mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (by positivity) h) (Real.sqrt_pos.2 Real.pi_pos))

def evidence : Registration arena (type_of% cauchy_corner_tail_trace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_tail_trace, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_tail_trace (Realization signature) Type Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTail.cauchy_corner_tail_trace.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTail.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p N => Real.sqrt Real.pi * Real.sqrt (p.2 / (p.1 + N))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTail
