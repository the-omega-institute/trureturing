import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyEndpointFlag
import Reg.Support.SingleDependentReadout

/-! # Source-bound readout for the normalized Cauchy endpoint flag -/

namespace Reg.D5.S3.Analytic.Fourier.CauchyEndpointFlag

open _root_.D5.S3.Analytic.Fourier.CauchyEndpointFlag
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Polynomial
open scoped Interval

noncomputable section

abbrev signature : Signature :=
  SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℝ[X])

def actual : Realization signature :=
  realize signature (fun _ ell n => endpointFlagVector ell n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ ell n, IsEndpointFlagVector ell n (R.readout () ell n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn := (h 0 0).2.2.2.1
  change (∫ x in (0 : ℝ)..1, (0 : ℝ[X]).eval x ^ 2) = 1 at hn
  norm_num at hn

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  change endpointFlagVector 0 0 ≠ endpointFlagVector 0 1
  intro h
  have h₀ := (endpointFlagVector_spec 0 0).2.2.1
  have h₁ : (endpointFlagVector 0 1).coeff 0 = 0 := by
    obtain ⟨p, hp⟩ := (endpointFlagVector_spec 0 1).1
    rw [hp, coeff_X_pow_mul']
    norm_num
  norm_num [h, h₁] at h₀

def family : Registration arena (type_of% @endpointFlagVector_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpointFlagVector_spec, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@endpointFlagVector_spec) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.CauchyEndpointFlag.unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyEndpointFlag.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ell n => endpointFlagVector ell n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyEndpointFlag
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

end

end Reg.D5.S3.Analytic.Fourier.CauchyEndpointFlag
