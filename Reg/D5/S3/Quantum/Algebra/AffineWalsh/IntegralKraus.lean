import D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the selected Kraus matrix in the signed permutation conclusion. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Matrix

set_option autoImplicit false
noncomputable section
universe u_1 u_2

private abbrev krausSignature : Signature :=
  signature (Σ _ : Type u_1, Σ I : Type u_2, I) (fun p => p.2.1 → Matrix p.1 p.1 ℤ)
    (fun p => Matrix p.1 p.1 ℤ)

private def actual : Realization krausSignature.{u_1, u_2} :=
  realize _ (fun _ p K => K p.2.2) (fun e => nomatch e)

private def erased : Realization krausSignature.{u_1, u_2} :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := krausSignature.{u_1, u_2}
  Law O := ∀ {ι : Type u_1} {I : Type u_2} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] (K : I → Matrix ι ι ℤ),
    (∑ j, (K j)ᵀ * K j = 1) →
    (∃ c : I → ℤ, ∀ j x, ∑ y, K j y x = c j) →
    ∃ (j : I) (σ : Equiv.Perm ι) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      (∀ y x, O.readout () ⟨ι, I, j⟩ K y x = if y = σ x then sign else 0) ∧
      (∀ k, k ≠ j → K k = 0)

private theorem erased_fails : ¬ arena.{u_1, u_2}.Law erased := by
  intro h
  let ι := ULift.{u_1} Unit
  let I := ULift.{u_2} Unit
  let K : I → Matrix ι ι ℤ := fun _ => 1
  have gram : ∑ j, (K j)ᵀ * K j = 1 := by simp [K]
  have columnSums : ∃ c : I → ℤ, ∀ j x, ∑ y, K j y x = c j := by
    refine ⟨fun _ => 1, fun j x => ?_⟩
    have eq : (default : ι) = x := Subsingleton.elim _ _
    simp [K, eq]
  obtain ⟨j, σ, sign, hsign, entries, _⟩ := h K gram columnSums
  let x : ι := ULift.up ()
  have eq := entries (σ x) x
  change (0 : ℤ) = if σ x = σ x then sign else 0 at eq
  rcases hsign with hs | hs <;> simp [hs] at eq

private theorem actual_dependence : ObservationalDependence krausSignature.{u_1, u_2} actual := by
  intro _
  let ι := ULift.{u_1} Unit
  let I := ULift.{u_2} Unit
  refine ⟨⟨ι, I, ULift.up ()⟩, fun _ => 0, fun _ => 1, ?_⟩
  change (0 : Matrix ι ι ℤ) ≠ 1
  exact zero_ne_one

def family : Registration arena.{u_1, u_2} (type_of% @integral_kraus_permutation.{u_1, u_2}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_kraus_permutation.{u_1, u_2}, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_kraus_permutation.{u_1, u_2}) (Realization krausSignature.{u_1, u_2}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus.integral_kraus_permutation.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize krausSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "body", "body",
        "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus
