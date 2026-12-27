import D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.UniverseSingleReadout

/-! Registrations for the Frobenius map of a finite field. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open LeanInformationAudit
open Polynomial Module

universe u v

namespace Subspaces

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ _ : Type u, Σ L : Type v, Field L)
    (fun p => p.2.1) (fun p => p.2.1)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, _, _⟩ s => s ^ Nat.card K) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ (p : ℕ) [Fact p.Prime] {K : Type u} {L : Type v} [Field K] [fL : Field L]
      [Algebra K L] [Finite L] [CharP K p],
    Nat.card {V : Submodule K L // ∀ x ∈ V, r.readout () ⟨K, L, fL⟩ x ∈ V} =
        (ordProj[p] (finrank K L) + 1) ^ ∑ d ∈ (ordCompl[p] (finrank K L)).divisors,
          d.totient / orderOf ((Nat.card K : ℕ) : ZMod d) ∧
      IsGreatest {c : ℕ∞ | ∃ C : Set (Submodule K L), (∀ V ∈ C, ∀ x ∈ V, x ^ Nat.card K ∈ V) ∧
          IsChain (· ≤ ·) C ∧ C.encard = c}
        (ordProj[p] (finrank K L) * ∑ d ∈ (ordCompl[p] (finrank K L)).divisors,
          d.totient / orderOf ((Nat.card K : ℕ) : ZMod d) + 1 : ℕ) ∧
      (IsChain (· ≤ ·) {V : Submodule K L | ∀ x ∈ V, x ^ Nat.card K ∈ V} ↔
        ∃ a, finrank K L = p ^ a) ∧
      ((∃ V : Fin (finrank K L + 1) → Submodule K L, Monotone V ∧
          (∀ i, ∀ x ∈ V i, x ^ Nat.card K ∈ V i) ∧ ∀ i, finrank K (V i) = i) ↔
        ordCompl[p] (finrank K L) ∣ Nat.card K - 1)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := (h 2 (K := F2.{u}) (L := F2.{v})).1
  have h1 := (frobenius_stable_subspaces 2 (K := F2.{u}) (L := F2.{v})).1
  exact card_subspaces_ne.{u, v} (f := fun x => x ^ Nat.card F2.{u}) pow_natCard_eq
    (h0.trans h1.symm)

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨F2.{u}, F2.{v}, inferInstance⟩, (0 : F2.{v}), (1 : F2.{v}), ?_⟩
  change (0 : F2.{v}) ^ Nat.card F2.{u} ≠ (1 : F2.{v}) ^ Nat.card F2.{u}
  rw [pow_natCard_eq, pow_natCard_eq]
  exact zero_ne_one

def source : Registration arena.{u, v} (type_of% @frobenius_stable_subspaces.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frobenius_stable_subspaces.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frobenius_stable_subspaces.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``frobenius_stable_subspaces "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice.Subspaces.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, _, _⟩ s => s ^ Nat.card K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
          "arg", "fn", "arg", "arg", "arg", "body", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Subspaces

namespace Zeros

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ _ : Type u, Σ L : Type v, Field L)
    (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, L, _⟩ s => Nat.card {z : L // (fun z : L => z ^ Nat.card K - z)^[s] z = 0})
      (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ (p : ℕ) [Fact p.Prime] {K : Type u} {L : Type v} [Field K] [fL : Field L]
      [Algebra K L] [Finite L] [CharP K p],
    (∀ k : ℕ, r.readout () ⟨K, L, fL⟩ k =
        Nat.card K ^ min k (ordProj[p] (finrank K L))) ∧
      (∀ (j : ℕ) (z : L), (fun z : L => z ^ Nat.card K - z)^[p ^ j] z = 0 ↔
        z ^ Nat.card K ^ p ^ j = z) ∧
      ((∃ a, finrank K L = p ^ a) ↔ ∀ z : L, algebraMap K L (Algebra.trace K L z) =
        (fun z : L => z ^ Nat.card K - z)^[finrank K L - 1] z)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := (h 2 (K := F2.{u}) (L := F2.{v})).1 0
  rw [Nat.zero_min, pow_zero] at h0
  exact zero_ne_one h0

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨F2.{u}, F2.{v}, inferInstance⟩, 0, 1, ?_⟩
  change Nat.card {z : F2.{v} // (fun z : F2.{v} => z ^ Nat.card F2.{u} - z)^[0] z = 0} ≠
    Nat.card {z : F2.{v} // (fun z : F2.{v} => z ^ Nat.card F2.{u} - z)^[1] z = 0}
  have h := (zeros_iterate_pow_sub_self 2 (K := F2.{u}) (L := F2.{v})).1
  rw [h, h, finrank_eq_one, natCard, Nat.factorization_one]
  decide

def source : Registration arena.{u, v} (type_of% @zeros_iterate_pow_sub_self.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zeros_iterate_pow_sub_self.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zeros_iterate_pow_sub_self.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``zeros_iterate_pow_sub_self "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice.Zeros.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, L, _⟩ s => Nat.card
      {z : L // (fun z : L => z ^ Nat.card K - z)^[s] z = 0}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
          "arg", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Zeros

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice
