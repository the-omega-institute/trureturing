import D5.S3.Analytic.Fourier.CauchyComplexShift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registration for the complex logarithmic evaluation. -/

set_option autoImplicit false

namespace Reg.D5.S3.Analytic.Fourier.CauchyComplexShift

open _root_.D5.S3.Analytic.Fourier.CauchyComplexShift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Complex LeanInformationAudit

noncomputable section

private abbrev Params := Σ _ : ℝ, Σ _ : ℝ, ℂ

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℂ)

private def observe (f : Params → ℝ → ℂ) : Realization signature :=
  realize signature (fun _ p u => f p u) (fun e => nomatch e)

private def kernel (p : Params) (u : ℝ) : ℂ := shiftedCauchy p.1 u p.2.1 p.2.2

def logArena : Arena where
  signature := signature
  Law R := ∀ {d u x : ℝ} {δ : ℂ},
    (u : ℂ) + δ ∈ slitPlane → ((d + x : ℝ) : ℂ) - δ ∈ slitPlane →
    R.readout () ⟨d, x, δ⟩ u =
      if (u : ℂ) + δ = ((d + x : ℝ) : ℂ) - δ then ((u : ℂ) + δ)⁻¹ else
        (log (((d + x : ℝ) : ℂ) - δ) - log ((u : ℂ) + δ)) /
          ((((d + x : ℝ) : ℂ) - δ) - ((u : ℂ) + δ))

private theorem kernel_at_two : shiftedCauchy 2 2 0 0 = (2 : ℂ)⁻¹ := by
  rw [shiftedCauchy_eq_log]
  · norm_num
  · norm_num [mem_slitPlane_iff]
  · norm_num [mem_slitPlane_iff]

private theorem kernel_at_four : shiftedCauchy 2 4 0 0 = ((Real.log 2 / 2 : ℝ) : ℂ) := by
  rw [shiftedCauchy_eq_log]
  · norm_num
    have h4 : log (4 : ℂ) = log (2 : ℂ) + log 2 := by
      rw [show (4 : ℂ) = (2 : ℂ) * 2 by norm_num]
      simpa [ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] using
        (log_mul_ofReal 2 (by norm_num) 2 (by norm_num))
    rw [h4]
    ring
  · norm_num [mem_slitPlane_iff]
  · norm_num [mem_slitPlane_iff]

private theorem kernel_dependence : shiftedCauchy 2 2 0 0 ≠ shiftedCauchy 2 4 0 0 := by
  rw [kernel_at_two, kernel_at_four]
  intro h
  have h' := congrArg Complex.re h
  have hlog := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  norm_num [Complex.log_re] at h' hlog
  linarith

private theorem shifted_rejected : ¬ logArena.Law (observe fun p u => kernel p u + 1) := by
  intro h
  have h' := @h 2 2 0 0 (by norm_num [mem_slitPlane_iff]) (by norm_num [mem_slitPlane_iff])
  change shiftedCauchy 2 2 0 0 + 1 = _ at h'
  rw [kernel_at_two] at h'
  norm_num at h'

def logEvidence : Registration logArena (type_of% @shiftedCauchy_eq_log) where
  actual := observe kernel
  bridge := Iff.rfl
  variation := ⟨@shiftedCauchy_eq_log, observe fun p u => kernel p u + 1, shifted_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    logArena.Law (observe kernel) (observe fun p u => kernel p u + 1) shifted_rejected
  dependence := fun _ => ⟨⟨2, 0, 0⟩, (2 : ℝ), (4 : ℝ), kernel_dependence⟩

def logAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shiftedCauchy_eq_log) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyComplexShift.shiftedCauchy_eq_log.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyComplexShift.logEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨logArena⟩
  objectArena := .source ⟨logArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source logArena ⟨logEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p u => shiftedCauchy p.1 u p.2.1 p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyComplexShift
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Fourier.CauchyComplexShift
