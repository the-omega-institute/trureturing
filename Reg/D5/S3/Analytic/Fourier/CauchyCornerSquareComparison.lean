import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCornerSquareComparison
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the logarithmic square comparison. -/

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.Analytic.Fourier.CauchyCornerSquareComparison
open _root_.D5.S3.Analytic.Fourier.CauchyCornerSquare
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory NullConeGravity HilbertSchmidt
open scoped ENNReal

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerSquareComparison

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ a m => 1 / 2 * Real.log (1 + 2 * m / a)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -3) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ (a m : ℝ), 0 < a → 0 ≤ m →
    ∃ (hS : MemLp (cornerKernel a m m) 2 ((volume : Measure ℝ).prod volume))
      (hB : MemLp (carlemanKernel a m) 2 ((volume : Measure ℝ).prod volume))
      (hST : IsTraceClass (integralKernelOp volume (cornerKernel a m m) hS))
      (hDT : IsTraceClass (integralKernelOp volume (cornerKernel a m m) hS -
        Complex.I • integralKernelOp volume (carlemanKernel a m) hB)),
      traceNorm (integralKernelOp volume (cornerKernel a m m) hS -
          Complex.I • integralKernelOp volume (carlemanKernel a m) hB) hDT ≤ Real.sqrt 2 ∧
        |traceNorm (integralKernelOp volume (cornerKernel a m m) hS) hST -
          V.readout () a m| ≤ Real.sqrt 2

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hS, _, hST, _, _, hbad⟩ := h 1 1 zero_lt_one zero_le_one
  change |traceNorm (integralKernelOp volume (cornerKernel 1 1 1) hS) hST - (-3)| ≤
    Real.sqrt 2 at hbad
  have hn := traceNorm_nonneg _ hST
  have hh : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith [(le_abs_self _).trans hbad]

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  change 1 / 2 * Real.log (1 + 2 * 0 / 1) ≠ 1 / 2 * Real.log (1 + 2 * 1 / 1)
  have hlog : 0 < Real.log (1 + 2 * 1 / 1) := Real.log_pos (by norm_num)
  rw [show (1 : ℝ) + 2 * 0 / 1 = 1 by norm_num, Real.log_one, mul_zero]
  exact ne_of_lt (mul_pos (by norm_num) hlog)

def evidence : Registration arena (type_of% cauchy_corner_square_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_square_comparison, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_square_comparison (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerSquareComparison.cauchy_corner_square_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerSquareComparison.evidence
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
    owner := `D5.S3.Analytic.Fourier.CauchyCornerSquareComparison
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "body", "arg", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerSquareComparison
