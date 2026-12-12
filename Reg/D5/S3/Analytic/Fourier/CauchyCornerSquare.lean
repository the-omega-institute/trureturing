import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCornerSquare
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the positive square trace formula. -/

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.Analytic.Fourier.CauchyCornerSquare
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory NullConeGravity HilbertSchmidt
open scoped ENNReal

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerSquare

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ a m => 1 / 2 * Real.log (1 + 2 * m / a)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ (a m : ℝ), 0 < a → 0 ≤ m →
    ∃ (hK : MemLp (carlemanKernel a m) 2 ((volume : Measure ℝ).prod volume))
      (hT : IsTraceClass (integralKernelOp volume (carlemanKernel a m) hK)),
      0 ≤ integralKernelOp volume (carlemanKernel a m) hK ∧
        traceNorm (integralKernelOp volume (carlemanKernel a m) hK) hT = V.readout () a m

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hK, hT, _, hbad⟩ := h 1 1 zero_lt_one zero_le_one
  change traceNorm (integralKernelOp volume (carlemanKernel 1 1) hK) hT = -1 at hbad
  have hn := traceNorm_nonneg _ hT
  linarith

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  change 1 / 2 * Real.log (1 + 2 * 0 / 1) ≠ 1 / 2 * Real.log (1 + 2 * 1 / 1)
  have hlog : 0 < Real.log (1 + 2 * 1 / 1) := Real.log_pos (by norm_num)
  rw [show (1 : ℝ) + 2 * 0 / 1 = 1 by norm_num, Real.log_one, mul_zero]
  exact ne_of_lt (mul_pos (by norm_num) hlog)

def evidence : Registration arena (type_of% carleman_square_trace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨carleman_square_trace, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    carleman_square_trace (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerSquare.carleman_square_trace.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerSquare.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a m => 1 / 2 * Real.log (1 + 2 * m / a))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerSquare
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerSquare
