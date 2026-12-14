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

abbrev causalSignature : Signature :=
  SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def causalActual : Realization causalSignature :=
  realize causalSignature (fun _ b t => (Ioi 0).indicator (density b) t) (fun e => nomatch e)

private def causalConstant : Realization causalSignature :=
  realize causalSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem causal_dependence : ObservationalDependence causalSignature causalActual := by
  intro r
  cases r
  refine ⟨1, 0, 1, ?_⟩
  change (Ioi 0).indicator (density 1) 0 ≠ (Ioi 0).indicator (density 1) 1
  simp only [indicator_of_mem (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one),
    indicator_of_notMem (show (0 : ℝ) ∉ Ioi 0 from fun h => (lt_irrefl (0 : ℝ)) (mem_Ioi.mp h)), density, one_mul, neg_one_mul]
  intro h
  linarith [Real.exp_pos (-1)]

abbrev causalArena : Arena where
  signature := causalSignature
  Law R := ∀ {b : ℝ}, 0 < b → MeasureTheory.Integrable (R.readout () b)

private theorem constant_density_not_integrable : ¬ causalArena.Law causalConstant := by
  intro h
  have hc : MeasureTheory.Integrable (fun _ : ℝ => (1 : ℝ)) :=
    h (b := 1) zero_lt_one
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    (MeasureTheory.integrable_const_iff_isFiniteMeasure one_ne_zero).1 hc
  exact (MeasureTheory.measure_lt_top MeasureTheory.volume (Set.univ : Set ℝ)).ne Real.volume_univ

def causalFamily : Registration causalArena (type_of% @causalDensity_integrable) where
  actual := causalActual
  bridge := Iff.rfl
  variation := ⟨@causalDensity_integrable, causalConstant, constant_density_not_integrable⟩
  sensitivity := SingleDependentReadout.sensitivity
    causalArena.Law causalActual causalConstant constant_density_not_integrable
  dependence := causal_dependence

def causalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@causalDensity_integrable) (Realization causalSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.ExponentialWindowComparison.causalDensity_integrable.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.ExponentialWindowComparison.causalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨causalArena⟩
  objectArena := .source ⟨causalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source causalArena ⟨causalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize causalSignature (fun _ b t => (Ioi 0).indicator (density b) t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.ExponentialWindowComparison
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
namespace ConvolutionRate

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ a => a) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; exact zero_ne_one⟩

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r s : ℝ}, 0 < s → s < r → ∀ t : ℝ,
    let ρ (q : ℝ) := (Ioi 0).indicator (density q)
    (∫ v, ρ r v * ρ s (t - v)) =
      (R.readout () () r * ρ s t - s * ρ r t) / (r - s)

private theorem erased_fails : ¬ arena.Law erased := by
  intro hlaw
  let ρ (q : ℝ) := (Ioi 0).indicator (density q)
  have h := hlaw (r := 2) (s := 1) (by norm_num) (by norm_num) 1
  have hexact := causalDensity_convolution (r := 2) (s := 1) (by norm_num) (by norm_num) 1
  change (∫ v, ρ 2 v * ρ 1 (1 - v)) =
    ((0 : ℝ) * ρ 1 1 - 1 * ρ 2 1) / (2 - 1) at h
  change (∫ v, ρ 2 v * ρ 1 (1 - v)) =
    ((2 : ℝ) * ρ 1 1 - 1 * ρ 2 1) / (2 - 1) at hexact
  rw [hexact] at h
  norm_num at h
  have hpos : 0 < ρ 1 1 := by
    change 0 < (Ioi (0 : ℝ)).indicator (density 1) 1
    rw [indicator_of_mem (show (1 : ℝ) ∈ Ioi 0 by norm_num)]
    simpa [density] using Real.exp_pos (-1)
  linarith only [h, hpos]

def source : Registration arena (type_of% (@causalDensity_convolution)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨causalDensity_convolution, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@causalDensity_convolution) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.ExponentialWindowComparison.causalDensity_convolution.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.ExponentialWindowComparison.ConvolutionRate.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.ExponentialWindowComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end ConvolutionRate

end Reg.D5.S3.Analytic.Fourier.ExponentialWindowComparison
