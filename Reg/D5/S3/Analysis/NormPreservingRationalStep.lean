import D5.S3.Analysis.NormPreservingRationalStep
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Analysis.NormPreservingRationalStep

open Polynomial
open _root_.D5.S3.Analysis.NormPreservingRationalStep
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ[X]) (fun _ => ℝ[X])

private def actual : Realization signature :=
  realize signature (fun _ _ P => P) (fun e => nomatch e)

private def vanishing : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ[X]) ≠ 1
  exact zero_ne_one

private abbrev coprimeArena : Arena where
  signature := signature
  Law R := ∀ P Q : ℝ[X], IsCoprime P Q →
    List.TFAE
      [{y : ℝ | ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖}.Infinite,
        (R.readout () () P) * P.comp (-X) = Q * Q.comp (-X),
        P = Q.comp (-X) ∨ P = -Q.comp (-X),
        ∀ y : ℝ, ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖]

private theorem coprime_rejected : ¬ coprimeArena.Law vanishing := by
  intro h
  have h₀ : (∀ y : ℝ, ‖aeval (Complex.I * y) (1 : ℝ[X])‖ = ‖aeval (Complex.I * y) (1 : ℝ[X])‖) →
      (0 : ℝ[X]) * (1 : ℝ[X]).comp (-X) = 1 * (1 : ℝ[X]).comp (-X) :=
    ((h 1 1 isCoprime_one_left).out 4 2).mp
  have h₁ := h₀ fun _ => rfl
  simp at h₁

def coprimeFamily : Registration coprimeArena
    (type_of% @norm_eq_on_imaginary_axis_tfae_of_isCoprime) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_eq_on_imaginary_axis_tfae_of_isCoprime, vanishing, coprime_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ coprime_rejected
  dependence := depends

def coprimeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_eq_on_imaginary_axis_tfae_of_isCoprime) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.NormPreservingRationalStep.norm_eq_on_imaginary_axis_tfae_of_isCoprime.__information_unit
  realizationName := `Reg.D5.S3.Analysis.NormPreservingRationalStep.coprimeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coprimeArena⟩
  objectArena := .source ⟨coprimeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coprimeArena ⟨coprimeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ P => P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.NormPreservingRationalStep
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev generalArena : Arena where
  signature := signature
  Law R := ∀ P Q : ℝ[X],
    List.TFAE
      [∃ s : Finset ℝ, max P.natDegree Q.natDegree < s.card ∧
          ∀ y ∈ s, 0 ≤ y ∧ ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖,
        (R.readout () () P) * P.comp (-X) = Q * Q.comp (-X),
        ∃ G S : ℝ[X], P = G * S ∧ (Q = G * S.comp (-X) ∨ Q = -(G * S.comp (-X))),
        ∀ y : ℝ, ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖]

private theorem general_rejected : ¬ generalArena.Law vanishing := by
  intro h
  have h₀ : (∀ y : ℝ, ‖aeval (Complex.I * y) (1 : ℝ[X])‖ = ‖aeval (Complex.I * y) (1 : ℝ[X])‖) →
      (0 : ℝ[X]) * (1 : ℝ[X]).comp (-X) = 1 * (1 : ℝ[X]).comp (-X) :=
    ((h 1 1).out 4 2).mp
  have h₁ := h₀ fun _ => rfl
  simp at h₁

def generalFamily : Registration generalArena
    (type_of% @norm_eq_on_imaginary_axis_tfae) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_eq_on_imaginary_axis_tfae, vanishing, general_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ general_rejected
  dependence := depends

def generalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_eq_on_imaginary_axis_tfae) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.NormPreservingRationalStep.norm_eq_on_imaginary_axis_tfae.__information_unit
  realizationName := `Reg.D5.S3.Analysis.NormPreservingRationalStep.generalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨generalArena⟩
  objectArena := .source ⟨generalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source generalArena ⟨generalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ P => P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.NormPreservingRationalStep
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analysis.NormPreservingRationalStep
