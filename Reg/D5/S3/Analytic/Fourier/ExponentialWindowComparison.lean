import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.ExponentialWindowComparison
import Reg.Support.SingleDependentReadout

/-! Observe the normalized Cauchy kernel by changing its second cell coordinate. -/

open _root_.D5.S3.Analytic.Fourier.ExponentialWindowComparison
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit MeasureTheory Set

namespace Reg.D5.S3.Analytic.Fourier.ExponentialWindowComparison

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ p y => (1 - Complex.I * ((p.1 * (p.2 - y) / 2 : ℝ) : ℂ))⁻¹)
    (fun e => nomatch e)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : ℝ}, 0 < A → ∀ (x y : ℝ),
    R.readout () ⟨A, x⟩ y = ∫ t in Ioi (0 : ℝ),
      (density (2 / A) t : ℂ) * Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have h₀ := h (A := 2) (by norm_num) 0 0
  rw [← kernel_eq_exponential (by norm_num : (0 : ℝ) < 2)] at h₀
  change (0 : ℂ) = (1 - Complex.I * ((2 * ((0 : ℝ) - 0) / 2 : ℝ) : ℂ))⁻¹ at h₀
  norm_num at h₀

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨2, 0⟩, 0, 1, ?_⟩
  change (1 - Complex.I * ((2 * ((0 : ℝ) - 0) / 2 : ℝ) : ℂ))⁻¹ ≠
    (1 - Complex.I * ((2 * ((0 : ℝ) - 1) / 2 : ℝ) : ℂ))⁻¹
  intro h
  have hh := congrArg Complex.im (inv_injective h)
  norm_num [Complex.mul_im, Complex.sub_im] at hh

def family : Registration arena (type_of% @kernel_eq_exponential) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernel_eq_exponential, zeroReadout, zero_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual zeroReadout zero_rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_eq_exponential) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.ExponentialWindowComparison.kernel_eq_exponential.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.ExponentialWindowComparison.family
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
    (fun _ p y => (1 - Complex.I * ((p.1 * (p.2 - y) / 2 : ℝ) : ℂ))⁻¹)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.ExponentialWindowComparison
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.ExponentialWindowComparison
