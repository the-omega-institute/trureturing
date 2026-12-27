import D5.S3.LinearAlgebra.GaloisSubspaces.LayerRigidity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.UniverseSingleReadout

/-! Registration for the layers shared by all equivariant bijections. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.LayerRigidity

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.LayerRigidity
open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open LeanInformationAudit
open Polynomial Module

universe u v

namespace Layers

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ _ : Field K, Σ _ : ℕ, ℕ)
    (fun ⟨K, _, n, _⟩ => Fin n → K) (fun ⟨K, _, n, _⟩ => Fin n → K)

private noncomputable def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨K, _, n, k⟩ s => (shift K n ^ k) s) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u} :=
  realize sig (fun _ ⟨_, _, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ (p : ℕ) [Fact p.Prime] {K : Type u} {L : Type v} [fK : Field K] [Field L] [Algebra K L]
      [Finite L] [CharP K p] {n a : ℕ} (_ : finrank K L = n) (_ : n = p ^ a) (k : ℕ),
    (∀ φ : (Fin n → K) ≃ L, (∀ w, φ (w + shift K n w) = φ w ^ Nat.card K) →
        φ '' {w | r.readout () ⟨K, fK, n, k⟩ w = 0} =
            {z | (fun z : L => z ^ Nat.card K - z)^[k] z = 0}) ↔
      (∃ j, k = p ^ j) ∨ n ≤ k

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨φ, hφ⟩ := (exists_injective_equivariant_iff 2 F2.{u} F2.{v} 1).2.2.2
    ⟨finrank_eq_one.symm, 0, rfl⟩
  have h0 := (h 2 (K := F2.{u}) (L := F2.{v}) (n := 1) (a := 0) finrank_eq_one rfl 1).2
    (Or.inl ⟨0, rfl⟩) φ hφ
  have h1 : (0 : F2.{v}) ∈ {z | (fun z : F2.{v} => z ^ Nat.card F2.{u} - z)^[1] z = 0} := by
    change (0 : F2.{v}) ^ Nat.card F2.{u} - 0 = 0
    rw [pow_natCard_eq, sub_zero]
  rw [← h0] at h1
  obtain ⟨w, hw, -⟩ := h1
  exact one_ne_zero (α := Fin 1 → F2.{u}) hw

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨F2.{u}, inferInstance, 1, 0⟩, (0 : Fin 1 → F2.{u}), (1 : Fin 1 → F2.{u}), ?_⟩
  change (shift F2.{u} 1 ^ 0) 0 ≠ (shift F2.{u} 1 ^ 0) 1
  rw [pow_zero]
  exact zero_ne_one (α := Fin 1 → F2.{u})

def source : Registration arena.{u, v} (type_of% @layer_preserved_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@layer_preserved_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@layer_preserved_iff.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``layer_preserved_iff "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.LayerRigidity.Layers.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, _, n, k⟩ s => (shift K n ^ k) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.LayerRigidity
    definition := none
    coordinates := #[2, 9, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "fn", "arg", "body", "body", "fn", "arg", "arg", "arg",
          "body", "fn", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Layers

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.LayerRigidity
