import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCornerThin
import Reg.Support.SingleDependentReadout

/-! The leading scale as a dependent readout of the normalized Cauchy corner. -/

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.Analytic.Fourier.CauchyCornerThin
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory NullConeGravity HilbertSchmidt Set
open MeasureTheory.Measure

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerThin

local notation "vol" => (volume : Measure ℝ)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ θ r => Real.sqrt (r * θ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ (r : ℝ) (J : Set ℝ) (θ : ℝ), 0 ≤ r → r < 1 →
    ((∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2)) →
    ∃ (hK : MemLp (tailKernel 1 r J) 2 (Measure.prod vol vol))
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      |traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT - V.readout () θ r| ≤
        V.readout () θ r * r / (Real.sqrt 3 * (1 - r)) ∧
      (0 < r → |traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT /
          V.readout () θ r - 1| ≤ r / (Real.sqrt 3 * (1 - r)))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hK, hT, habs, _⟩ := h 0 (Ioi 0) (Real.pi / 2) le_rfl zero_lt_one (Or.inr ⟨rfl, rfl⟩)
  change |traceNorm (integralKernelOp vol (tailKernel 1 0 (Ioi 0)) hK) hT - (-1)| ≤
    (-1 : ℝ) * 0 / (Real.sqrt 3 * (1 - 0)) at habs
  have hnonneg := traceNorm_nonneg _ hT
  have hle := (le_abs_self _).trans habs
  simp only [mul_zero, zero_div] at hle
  linarith

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨Real.pi / 2, 0, 1 / 2, ?_⟩
  change Real.sqrt (0 * (Real.pi / 2)) ≠ Real.sqrt ((1 / 2) * (Real.pi / 2))
  rw [zero_mul, Real.sqrt_zero]
  exact ne_of_lt (Real.sqrt_pos.2 (by positivity))

def evidence : Registration arena (type_of% cauchy_corner_thin_leading) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_thin_leading, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_thin_leading (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerThin.cauchy_corner_thin_leading.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerThin.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ θ r => Real.sqrt (r * θ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerThin
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerThin
