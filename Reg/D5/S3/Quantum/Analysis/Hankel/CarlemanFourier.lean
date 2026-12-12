import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CarlemanFourier
import Reg.Support.SingleDependentReadout

/-! A readout of the continuous Hankel kernel's Fourier transform at angular frequency ξ. -/

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanFourier

open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Real
open scoped FourierTransform

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ _ ξ => 𝓕 (fun w : ℝ => (continuousKernel w : ℂ)) (ξ / (2 * π)))
    (fun e => nomatch e)

def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ ξ : ℝ, R.readout () () ξ = (carlemanSpectrum ξ : ℂ)

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  have h0 := h 0
  change (0 : ℂ) = (carlemanSpectrum 0 : ℂ) at h0
  norm_num [carlemanSpectrum] at h0

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro hf
  change 𝓕 (fun w : ℝ => (continuousKernel w : ℂ)) (0 / (2 * π)) =
    𝓕 (fun w : ℝ => (continuousKernel w : ℂ)) (1 / (2 * π)) at hf
  rw [continuousKernel_fourier, continuousKernel_fourier] at hf
  have he : carlemanSpectrum 0 = carlemanSpectrum 1 := Complex.ofReal_injective hf
  have hc : 1 < cosh π := one_lt_cosh.mpr pi_ne_zero
  have hs : carlemanSpectrum 1 < carlemanSpectrum 0 := by
    unfold carlemanSpectrum
    simp only [mul_one, mul_zero, cosh_zero, one_pow]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by nlinarith [mul_pos (sub_pos.mpr hc) (by linarith : 0 < cosh π + 1)])
  exact hs.ne he.symm

def family : Registration arena (type_of% @continuousKernel_fourier) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨continuousKernel_fourier, zero, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual zero
    zero_rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuousKernel_fourier) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.continuousKernel_fourier.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanFourier.family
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
    (fun _ _ ξ => 𝓕 (fun w : ℝ => (continuousKernel w : ℂ)) (ξ / (2 * π)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CarlemanFourier
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanFourier
