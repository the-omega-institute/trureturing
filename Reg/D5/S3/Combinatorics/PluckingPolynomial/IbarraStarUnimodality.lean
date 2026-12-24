import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality

/-! The readout is the polynomial of a star at a given assignment of delays. -/

namespace Reg.D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality

open _root_.D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Polynomial

set_option autoImplicit false
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin n → ℕ)
    (fun _ => Polynomial ℤ)

private def actual : Realization signature :=
  realize signature (fun _ n f => starPlucking n f) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => X ^ 2 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (f : Fin n → ℕ) (_ : ∀ i, f i = 1 ∨ f i = 2),
    ∃ m : ℕ,
      (∀ i j : ℕ, i ≤ j → j ≤ m → (R.readout () n f).coeff i ≤ (R.readout () n f).coeff j) ∧
      (∀ i j : ℕ, m ≤ i → i ≤ j → (R.readout () n f).coeff j ≤ (R.readout () n f).coeff i)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨m, up, down⟩ := h 1 (fun _ => 1) (fun _ => Or.inl rfl)
  by_cases hm : m = 0
  · have he := down 1 2 (by omega) (by decide)
    change (X ^ 2 + 1 : Polynomial ℤ).coeff 2 ≤ (X ^ 2 + 1 : Polynomial ℤ).coeff 1 at he
    simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at he
  · have he := up 0 1 (by decide) (by omega)
    change (X ^ 2 + 1 : Polynomial ℤ).coeff 0 ≤ (X ^ 2 + 1 : Polynomial ℤ).coeff 1 at he
    simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at he

def family : Registration arena (type_of% @starPlucking_coeff_unimodal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨starPlucking_coeff_unimodal, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨1, fun _ => 1, fun _ => 2, ?_⟩
    change starPlucking 1 (fun _ => 1) ≠ starPlucking 1 (fun _ => 2)
    simp [starPlucking]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@starPlucking_coeff_unimodal) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality.starPlucking_coeff_unimodal.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n f => starPlucking n f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality
