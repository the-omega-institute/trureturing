import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCornerRectangle
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations of the rectangular comparison and the half-line convergence. -/

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.Analytic.Fourier.CauchyCornerRectangle
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory NullConeGravity HilbertSchmidt Set Filter
open scoped Topology

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerRectangle

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)

namespace Comparison

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ a m => 1 / 2 * Real.log (1 + 2 * m / a)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -3) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ (a m : ℝ) (J : Set ℝ), 0 < a → 0 ≤ m →
    MeasurableSet J → Ioo 0 m ⊆ J → J ⊆ Ioi 0 →
    ∃ (hC : MemLp (tailKernel a m J) 2 volPair)
      (hCT : IsTraceClass (integralKernelOp vol (tailKernel a m J) hC)),
      -Real.sqrt 2 ≤
        traceNorm (integralKernelOp vol (tailKernel a m J) hC) hCT - V.readout () a m ∧
      traceNorm (integralKernelOp vol (tailKernel a m J) hC) hCT - V.readout () a m ≤
        Real.sqrt 2 + Real.sqrt Real.pi * Real.sqrt (m / (a + m))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hC, hCT, _, hbad⟩ := h 1 0 ∅ zero_lt_one le_rfl MeasurableSet.empty
    (by simp) (empty_subset _)
  change traceNorm (integralKernelOp vol (tailKernel 1 0 ∅) hC) hCT - (-3) ≤
    Real.sqrt 2 + Real.sqrt Real.pi * Real.sqrt (0 / (1 + 0)) at hbad
  simp only [zero_div, Real.sqrt_zero, mul_zero, add_zero] at hbad
  have hn := traceNorm_nonneg _ hCT
  have hh : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith only [hbad, hn, hh]

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  change 1 / 2 * Real.log (1 + 2 * 0 / 1) ≠ 1 / 2 * Real.log (1 + 2 * 1 / 1)
  have hlog : 0 < Real.log (1 + 2 * 1 / 1) := Real.log_pos (by norm_num)
  rw [show (1 : ℝ) + 2 * 0 / 1 = 1 by norm_num, Real.log_one, mul_zero]
  exact ne_of_lt (mul_pos (by norm_num) hlog)

def evidence : Registration arena (type_of% cauchy_corner_rectangle_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_rectangle_comparison, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_rectangle_comparison (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerRectangle.cauchy_corner_rectangle_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerRectangle.Comparison.evidence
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
    owner := `D5.S3.Analytic.Fourier.CauchyCornerRectangle
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Comparison

namespace Convergence

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p N => Real.sqrt Real.pi * Real.sqrt (p.2 / (p.1 + N)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def law (V : Realization signature) : Prop :=
  ∀ (a m : ℝ), 0 < a → 0 ≤ m →
    ∃ (hHalf : MemLp (tailKernel a m (Ioi 0)) 2 volPair)
      (hHalfT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi 0)) hHalf))
      (hK : ∀ N : ℝ, MemLp (cornerKernel a m N) 2 volPair)
      (hT : ∀ N, IsTraceClass (integralKernelOp vol (cornerKernel a m N) (hK N))),
      (∀ N : ℝ, 0 ≤ N → ∃ hD : MemLp (tailKernel a m (Ioi N)) 2 volPair,
        integralKernelOp vol (tailKernel a m (Ioi 0)) hHalf -
          integralKernelOp vol (cornerKernel a m N) (hK N) =
            integralKernelOp vol (tailKernel a m (Ioi N)) hD ∧
        ‖TraceClass.ofOperator _ hHalfT - TraceClass.ofOperator _ (hT N)‖ ≤
          V.readout () ⟨a, m⟩ N) ∧
      Tendsto (fun N => TraceClass.ofOperator _ (hT N)) atTop
        (𝓝 (TraceClass.ofOperator _ hHalfT))

def arena : Arena where
  signature := signature
  Law := law

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hHalfT, _, hT, hb, _⟩ := h 1 0 zero_lt_one le_rfl
  obtain ⟨_, _, hbad⟩ := hb 0 le_rfl
  change ‖TraceClass.ofOperator _ hHalfT - TraceClass.ofOperator _ (hT 0)‖ ≤ -1 at hbad
  exact (not_le_of_gt (lt_of_lt_of_le (by norm_num) (norm_nonneg _))) hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change Real.sqrt Real.pi * Real.sqrt (1 / (1 + 0)) ≠
    Real.sqrt Real.pi * Real.sqrt (1 / (1 + 1))
  have h : (1 : ℝ) / (1 + 1) < 1 / (1 + 0) := by norm_num
  exact ne_of_gt (mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (by positivity) h) (Real.sqrt_pos.2 Real.pi_pos))

def evidence : Registration arena (type_of% cauchy_corner_half_line_convergence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_half_line_convergence, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_half_line_convergence (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerRectangle.cauchy_corner_half_line_convergence.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerRectangle.Convergence.evidence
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
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerRectangle
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "fn", "arg", "body", "body",
        "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Convergence

end Reg.D5.S3.Analytic.Fourier.CauchyCornerRectangle
