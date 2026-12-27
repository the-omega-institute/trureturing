import D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.UniverseSingleReadout

/-! Registrations for the number of invariant subspaces and for invariant flags. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open LeanInformationAudit
open Polynomial Module

universe u v

namespace Count

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Gal(L/K))
    (fun p => p.2.1) (fun p => p.2.1)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, σ⟩ s => σ s) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [fL : Field L] [aKL : Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (_ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ),
    Nat.card {V : Submodule K L // ∀ x ∈ V, r.readout () ⟨K, L, fK, fL, aKL, σ⟩ x ∈ V} =
        (ordProj[p] (finrank K L) + 1) ^
          {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ X ^ finrank K L - 1}.ncard ∧
      IsGreatest {m : ℕ∞ | ∃ c : Set (Submodule K L), (∀ V ∈ c, ∀ x ∈ V, σ x ∈ V) ∧
          IsChain (· ≤ ·) c ∧ c.encard = m}
        (ordProj[p] (finrank K L) *
          {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ X ^ finrank K L - 1}.ncard + 1 : ℕ)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := (h (K := F2.{u}) (L := F2.{v}) 2 1 mem_zpowers).1
  have h1 := (invariant_subspaces_count (K := F2.{u}) (L := F2.{v}) 2 1 mem_zpowers).1
  exact card_subspaces_ne.{u, v} (f := (1 : Gal(F2.{v}/F2.{u}))) (fun _ => rfl) (h0.trans h1.symm)

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  exact ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 1⟩, (0 : F2.{v}),
      (1 : F2.{v}), zero_ne_one (α := F2.{v})⟩

def source : Registration arena.{u, v} (type_of% @invariant_subspaces_count.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@invariant_subspaces_count.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@invariant_subspaces_count.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``invariant_subspaces_count "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains.Count.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨_, _, _, _, _, σ⟩ s => σ s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg", "fn", "arg", "arg", "arg", "body", "body", "body", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

namespace Flags

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Gal(L/K))
    (fun p => p.2.1) (fun p => p.2.1)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, σ⟩ s => σ s) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [fL : Field L] [aKL : Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (σ : Gal(L/K))
          (_ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ),
    (∃ V : Fin (finrank K L + 1) → Submodule K L, Monotone V ∧
        (∀ i, ∀ x ∈ V i, r.readout () ⟨K, L, fK, fL, aKL, σ⟩ x ∈ V i) ∧
        ∀ i, finrank K (V i) = i) ↔ (X ^ finrank K L - 1 : K[X]).Splits

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have hs : (X ^ finrank F2.{u} F2.{v} - 1 : F2.{u}[X]).Splits := by
    rw [finrank_eq_one, pow_one]
    simpa using Splits.X_sub_C (1 : F2.{u})
  obtain ⟨V, -, h1, h2⟩ := (h (K := F2.{u}) (L := F2.{v}) 1 mem_zpowers).2 hs
  have h3 : (1 : F2.{v}) ∈ V 0 := h1 0 0 (zero_mem _)
  rw [Submodule.finrank_eq_zero.1 (h2 0), Submodule.mem_bot] at h3
  exact one_ne_zero h3

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  exact ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 1⟩, (0 : F2.{v}),
      (1 : F2.{v}), zero_ne_one (α := F2.{v})⟩

def source : Registration arena.{u, v} (type_of% @exists_invariant_flag_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_invariant_flag_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_invariant_flag_iff.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``exists_invariant_flag_iff "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains.Flags.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨_, _, _, _, _, σ⟩ s => σ s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
          "arg", "arg", "body", "arg", "fn", "arg", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Flags

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.InvariantChains
