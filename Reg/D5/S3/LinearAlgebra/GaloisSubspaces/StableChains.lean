import D5.S3.LinearAlgebra.GaloisSubspaces.StableChains
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.UniverseSingleReadout

/-! Registrations for chains of Galois-stable subspaces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.StableChains

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.StableChains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open LeanInformationAudit
open Polynomial Module

universe u v

namespace Kernels

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Gal(L/K))
    (fun _ => ℕ) (fun ⟨K, L, _, _, _, _⟩ => Submodule K L)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, σ⟩ s => LinearMap.ker ((σ.toLinearMap - 1) ^ s))
      (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, _⟩ _ => ⊤) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [fL : Field L] [aKL : Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (_ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) {a : ℕ} (_ : finrank K L = p ^ a)
    (V : Submodule K L),
    (∀ x ∈ V, σ x ∈ V) ↔ ∃ k ≤ finrank K L, V = r.readout () ⟨K, L, fK, fL, aKL, σ⟩ k

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨k, -, h0⟩ := (h (K := F2.{u}) (L := F2.{v}) 2 1 mem_zpowers (a := 0) finrank_eq_one ⊥).1
    fun _ hx => hx
  exact bot_ne_top h0

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  exact ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 1⟩, 0, 1, fun h =>
    bot_ne_top (ker_pow_zero.symm.trans (h.trans ker_pow_one))⟩

def source : Registration arena.{u, v} (type_of% @invariant_iff_exists_ker_pow.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@invariant_iff_exists_ker_pow.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@invariant_iff_exists_ker_pow.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``invariant_iff_exists_ker_pow "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.StableChains.Kernels.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨_, _, _, _, _, σ⟩ s => LinearMap.ker
      ((σ.toLinearMap - 1) ^ s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.StableChains
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Kernels

namespace Orders

private abbrev sig : Signature :=
  signature ℕ
    (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization sig :=
  realize sig (fun _ p s => p ^ s) (fun e => nomatch e)

private noncomputable def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar K p],
    IsChain (· ≤ ·) {V : Submodule K L | ∀ g : Gal(L/K), ∀ x ∈ V, g x ∈ V} ↔
      IsCyclic Gal(L/K) ∧ ∃ a, Nat.card Gal(L/K) = r.readout () p a

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have hs : Subsingleton Gal(F2.{v}/F2.{u}) := ⟨fun a b => (eq_one a).trans (eq_one b).symm⟩
  have hc := (galois_stable_isChain_iff (K := F2.{u}) (L := F2.{v}) 2).2
    ⟨⟨1, mem_zpowers⟩, 0, Nat.card_unique⟩
  obtain ⟨-, a, h0⟩ := (h (K := F2.{u}) (L := F2.{v}) 2).1 hc
  exact one_ne_zero ((Nat.card_unique (α := Gal(F2.{v}/F2.{u}))).symm.trans h0)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨2, 0, 1, (by decide : 2 ^ 0 ≠ 2 ^ 1)⟩

def source : Registration arena.{u, v} (type_of% @galois_stable_isChain_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@galois_stable_isChain_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@galois_stable_isChain_iff.{u, v}) (Realization sig) Unit Unit where
  unitName := .str ``galois_stable_isChain_iff "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.StableChains.Orders.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s => p ^ s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.StableChains
    definition := none
    coordinates := #[7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
          "arg", "arg", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orders

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.StableChains
