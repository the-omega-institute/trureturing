import D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.GaloisSubspaces.WordsOfLengthOne
import Reg.Support.UniverseSingleReadout

/-! Registrations for Cantor bases. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases
open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open _root_.Reg.Support.GaloisSubspaces.WordsOfLengthOne (step_one)
open LeanInformationAudit
open Polynomial Module

universe u v

namespace Bases

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ _ : Type u, Σ L : Type v, Σ _ : Field L, Σ _ : ℕ, L)
    (fun ⟨_, _, _, n, _⟩ => Fin n) (fun p => p.2.1)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, L, _, n, θ⟩ s => (fun z : L => z ^ Nat.card K - z)^[n - 1 - s] θ)
      (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _⟩ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ (p : ℕ) [Fact p.Prime] {K : Type u} {L : Type v} [Field K] [fL : Field L] [Algebra K L]
      [Finite L] [CharP K p] {n : ℕ} (_ : finrank K L = n) (φ : (Fin n → K) →ₗ[K] L),
    List.TFAE [
      Function.Bijective φ ∧ ∀ w, φ (w + shift K n w) = φ w ^ Nat.card K,
      (∀ i : Fin n, (i : ℕ) = 0 →
          φ (Pi.single i 1) ≠ 0 ∧ φ (Pi.single i 1) ^ Nat.card K = φ (Pi.single i 1)) ∧
        ∀ i j : Fin n, (j : ℕ) + 1 = i →
          φ (Pi.single i 1) ^ Nat.card K - φ (Pi.single i 1) = φ (Pi.single j 1),
      (∃ a, n = p ^ a) ∧ ∃ θ : L, Algebra.trace K L θ ≠ 0 ∧
        ∀ i : Fin n, φ (Pi.single i 1) =
          r.readout () ⟨K, L, fL, n, θ⟩ i]

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := (h 2 (K := F2.{u}) (L := F2.{v}) (n := 1) finrank_eq_one (coord 0)).out 1 3
  obtain ⟨-, θ, -, h2⟩ := h0.1 ⟨coord_bijective, fun w => by rw [step_one, pow_natCard_eq]⟩
  have h3 : (coord 0 (Pi.single 0 1 : Fin 1 → F2.{u}) : F2.{v}) = 0 := h2 0
  rw [coord_apply, Pi.single_eq_same, map_one] at h3
  exact one_ne_zero h3

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨F2.{u}, F2.{v}, inferInstance, 2, (1 : F2.{v})⟩, (0 : Fin 2), (1 : Fin 2), ?_⟩
  change (1 : F2.{v}) ^ Nat.card F2.{u} - 1 ≠ 1
  rw [pow_natCard_eq, sub_self]
  exact zero_ne_one

def source : Registration arena.{u, v} (type_of% @cantor_basis_tfae.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cantor_basis_tfae.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cantor_basis_tfae.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``cantor_basis_tfae "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases.Bases.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, L, _, n, θ⟩ s =>
      (fun z : L => z ^ Nat.card K - z)^[n - 1 - s] θ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases
    definition := none
    coordinates := #[2, 3, 9, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "arg", "arg", "arg", "fn", "arg", "arg", "arg", "body", "arg", "body",
          "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bases

namespace Count

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Σ n : ℕ,
    (Fin n → K) ≃ₗ[K] L)
    (fun ⟨K, _, _, _, _, n, _⟩ => Fin n → K) (fun p => p.2.1)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, _, _, _, _, _, φ⟩ s => φ s ^ Nat.card K) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, _, _⟩ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ (p : ℕ) [Fact p.Prime] {K : Type u} {L : Type v} [fK : Field K] [fL : Field L]
      [aKL : Algebra K L] [Finite L] [CharP K p] {n : ℕ} (_ : finrank K L = n) (_ : ∃ a, n = p ^ a),
    Nat.card {φ : (Fin n → K) ≃ₗ[K] L // ∀ w, φ (w + shift K n w) = r.readout ()
        ⟨K, L, fK, fL, aKL, n, φ⟩ w} =
      Nat.card K ^ n - Nat.card K ^ (n - 1)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := h 2 (K := F2.{u}) (L := F2.{v}) (n := 1) finrank_eq_one ⟨0, rfl⟩
  have h1 : IsEmpty {φ : (Fin 1 → F2.{u}) ≃ₗ[F2.{u}] F2.{v} //
      ∀ w, φ (w + shift F2.{u} 1 w) = 0} := ⟨fun φ => by
    have h2 := φ.1.injective ((φ.2 0).trans (φ.2 1).symm)
    have h3 : (0 : F2.{u}) + 0 = 1 + 0 := congrFun h2 0
    rw [add_zero, add_zero] at h3
    exact zero_ne_one h3⟩
  have h2 : Nat.card {φ : (Fin 1 → F2.{u}) ≃ₗ[F2.{u}] F2.{v} //
      ∀ w, φ (w + shift F2.{u} 1 w) = 0} = 0 := Nat.card_of_isEmpty
  have h3 := h2.symm.trans h0
  rw [natCard] at h3
  exact absurd h3 (by decide)

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  let φ : (Fin 1 → F2.{u}) ≃ₗ[F2.{u}] F2.{v} := LinearEquiv.ofBijective _ coord_bijective
  refine ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 1, φ⟩,
    (0 : Fin 1 → F2.{u}), (1 : Fin 1 → F2.{u}), fun h => ?_⟩
  change φ 0 ^ Nat.card F2.{u} = φ 1 ^ Nat.card F2.{u} at h
  rw [pow_natCard_eq, pow_natCard_eq] at h
  exact zero_ne_one (α := Fin 1 → F2.{u}) (φ.injective h)

def source : Registration arena.{u, v} (type_of% @card_linear_equivariant.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_linear_equivariant.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_linear_equivariant.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``card_linear_equivariant "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases.Count.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, _, _, _, _, _, φ⟩ s => φ s ^ Nat.card K)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases
    definition := none
    coordinates := #[2, 3, 9, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "fn", "arg", "arg", "arg", "body", "body", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases
