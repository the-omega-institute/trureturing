import D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.UniverseSingleReadout

/-! Registrations for the invariant subspaces of a cyclic extension. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open LeanInformationAudit
open Polynomial Module

universe u v

namespace Subspaces

private abbrev sig : Signature :=
  signature (Σ K : Type u, Field K)
    (fun ⟨K, _⟩ => Polynomial K) (fun _ => ℕ)

private noncomputable def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨_, _⟩ s => natDegree s) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [Field L] [Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (σ : Gal(L/K))
    (_ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ),
    (∀ d : K[X], d.Monic → d ∣ X ^ finrank K L - 1 →
        (∀ x ∈ LinearMap.ker (aeval σ.toLinearMap d),
          σ x ∈ LinearMap.ker (aeval σ.toLinearMap d)) ∧
        finrank K (LinearMap.ker (aeval σ.toLinearMap d)) = r.readout () ⟨K, fK⟩ d) ∧
    (∀ V : Submodule K L, (∀ x ∈ V, σ x ∈ V) →
        ∃! d : K[X], d.Monic ∧ d ∣ X ^ finrank K L - 1 ∧
          V = LinearMap.ker (aeval σ.toLinearMap d)) ∧
    (∀ d d' : K[X], d.Monic → d ∣ X ^ finrank K L - 1 →
        (LinearMap.ker (aeval σ.toLinearMap d) ≤ LinearMap.ker (aeval σ.toLinearMap d') ↔
          d ∣ d'))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := ((h (K := F2.{u}) (L := F2.{v}) 1 mem_zpowers).1 1 monic_one (one_dvd _)).2
  have h1 := ((cyclic_invariant_subspaces (K := F2.{u}) (L := F2.{v}) 1 mem_zpowers).1 1 monic_one
    (one_dvd _)).2
  exact one_ne_zero (h0.symm.trans (h1.trans natDegree_one))

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨F2.{u}, inferInstance⟩, 1, X, ?_⟩
  change natDegree (1 : F2.{u}[X]) ≠ natDegree (X : F2.{u}[X])
  rw [natDegree_one, natDegree_X]
  exact zero_ne_one

def source : Registration arena.{u, v} (type_of% @cyclic_invariant_subspaces.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cyclic_invariant_subspaces.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cyclic_invariant_subspaces.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``cyclic_invariant_subspaces "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions.Subspaces.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨_, _⟩ s => natDegree s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
          "arg", "body", "body", "body", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Subspaces

namespace Kernels

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Gal(L/K))
    (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, _, _, _, _, σ⟩ s => finrank K (LinearMap.ker ((σ.toLinearMap - 1) ^ s)))
      (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [fL : Field L] [aKL : Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (_ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ),
    (∀ k : ℕ, r.readout () ⟨K, L, fK, fL, aKL, σ⟩ k =
      min k (ordProj[p] (finrank K L))) ∧
    ∀ j : ℕ, LinearMap.ker ((σ.toLinearMap - 1) ^ p ^ j) =
      Subalgebra.toSubmodule
        (IntermediateField.fixedField (Subgroup.zpowers (σ ^ p ^ j))).toSubalgebra

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := (h (K := F2.{u}) (L := F2.{v}) 2 1 mem_zpowers).1 0
  exact one_ne_zero (h0.trans (Nat.zero_min _))

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  exact ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 1⟩, 0, 1, fun h =>
    zero_ne_one (finrank_ker_pow_zero.symm.trans (h.trans finrank_ker_pow_one))⟩

def source : Registration arena.{u, v} (type_of% @ker_sub_one_pow.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ker_sub_one_pow.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ker_sub_one_pow.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``ker_sub_one_pow "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions.Kernels.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, _, _, _, _, σ⟩ s => finrank K
      (LinearMap.ker ((σ.toLinearMap - 1) ^ s))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Kernels

namespace Fields

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Gal(L/K))
    (fun _ => ℕ) (fun ⟨K, L, _, _, _, _⟩ => Submodule K L)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, σ⟩ s => LinearMap.ker ((σ.toLinearMap - 1) ^ s))
      (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, _⟩ _ => ⊥) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [fL : Field L] [aKL : Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (_ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) (k : ℕ),
    (∃ E : IntermediateField K L,
        Subalgebra.toSubmodule E.toSubalgebra = r.readout () ⟨K, L, fK, fL, aKL, σ⟩ k) ↔
      (∃ j, k = p ^ j) ∨ ordProj[p] (finrank K L) ≤ k

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨E, h0⟩ := (h (K := F2.{u}) (L := F2.{v}) 2 1 mem_zpowers 1).2 (Or.inl ⟨0, rfl⟩)
  have h1 : (1 : F2.{v}) ∈ Subalgebra.toSubmodule E.toSubalgebra := E.one_mem
  rw [h0] at h1
  exact one_ne_zero ((Submodule.mem_bot F2.{u}).1 h1)

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  exact ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 1⟩, 0, 1, fun h =>
    bot_ne_top (ker_pow_zero.symm.trans (h.trans ker_pow_one))⟩

def source : Registration arena.{u, v} (type_of% @ker_sub_one_pow_isField_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ker_sub_one_pow_isField_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ker_sub_one_pow_isField_iff.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``ker_sub_one_pow_isField_iff "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions.Fields.source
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
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fields

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CyclicExtensions
