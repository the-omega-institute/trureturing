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


namespace RateRealPart

local notation "ρ" => ((Real.sqrt 2)⁻¹)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ a x => ρ * (a / 2 + x)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ a x : ℝ, (rate a x).re = V.readout () a x

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hzero : (rate 0 1).re = 0 := h 0 1
  simp [rate_re] at hzero

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change ρ * (0 / 2 + 0) ≠ ρ * (0 / 2 + 1)
  have hρ : 0 < ρ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  simpa using hρ.ne

def evidence : Registration arena (type_of% rate_re) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rate_re, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    rate_re (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTrace.rate_re.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTrace.RateRealPart.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a x => ρ * (a / 2 + x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTrace
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RateRealPart


namespace DenominatorRealPart

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => z.re) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ a x y : ℝ, V.readout () () (denom a x y) = a

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact zero_ne_one (show (0 : ℝ) = 1 from h 1 0 0)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℂ).re ≠ (1 : ℂ).re
  simp

def evidence : Registration arena (type_of% denom_re) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨denom_re, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    denom_re (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTrace.denom_re.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTrace.DenominatorRealPart.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DenominatorRealPart


namespace RateAddition

local notation "ρ" => ((Real.sqrt 2)⁻¹)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ p y => rate p.1 p.2 + rate p.1 y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ a x y : ℝ, V.readout () ⟨a, x⟩ y = rotation * denom a x y

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he : (0 : ℂ) = rotation * denom 0 0 1 := h 0 0 1
  rw [← rate_add] at he
  have hρ : 0 < ρ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  exact hρ.ne (by simpa [Complex.add_re, rate_re] using congrArg Complex.re he)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0⟩, 0, 1, ?_⟩
  change rate 0 0 + rate 0 0 ≠ rate 0 0 + rate 0 1
  intro he
  have hρ : 0 < ρ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  exact hρ.ne (by simpa [Complex.add_re, rate_re] using congrArg Complex.re he)

def evidence : Registration arena (type_of% rate_add) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rate_add, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    rate_add (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTrace.rate_add.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTrace.RateAddition.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p y => rate p.1 p.2 + rate p.1 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTrace
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RateAddition


namespace RotationNorm

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := V.readout () () rotation = 1

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact zero_ne_one (show (0 : ℝ) = 1 from h)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  simp

def evidence : Registration arena (type_of% rotation_norm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rotation_norm, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    rotation_norm (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTrace.rotation_norm.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTrace.RotationNorm.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RotationNorm

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTrace
