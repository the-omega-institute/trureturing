import D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.UniverseSingleReadout

/-! Registrations for cyclic extensions of prime power degree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open LeanInformationAudit
open Polynomial Module

universe u v w

namespace Traces

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ L : Type v, Σ _ : Field L, Σ E : Type w, Σ _ : Field E, Algebra E L)
    (fun p => p.1) (fun p => p.1)

private noncomputable def actual : Realization sig.{v, w} :=
  realize sig (fun _ ⟨L, _, E, _, _⟩ s => algebraMap E L (Algebra.trace E L s)) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{v, w} :=
  realize sig (fun _ ⟨_, _, _, _, _⟩ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{v, w}
  Law r := ∀ {K : Type u} {L : Type v} [Field K] [fL : Field L] [Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (_ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) {a : ℕ} (_ : finrank K L = p ^ a)
    (E : Type w) [fE : Field E] [Algebra K E] [aEL : Algebra E L] [IsScalarTower K E L],
    LinearMap.range (IsScalarTower.toAlgHom K E L).toLinearMap =
        LinearMap.ker ((σ.toLinearMap - 1) ^ finrank K E) ∧
      ∀ x : L, r.readout () ⟨L, fL, E, fE, aEL⟩ x =
        ((σ.toLinearMap - 1) ^ (finrank K L - finrank K E)) x

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  have h0 := (h (K := F2.{u}) (L := F2.{v}) 2 1 mem_zpowers (a := 0) finrank_eq_one F2.{w}).2 1
  rw [finrank_eq_one, finrank_eq_one, Nat.sub_self, pow_zero, Module.End.one_apply] at h0
  exact zero_ne_one (α := F2.{v}) h0

private theorem dependence : ObservationalDependence sig.{v, w} actual := by
  intro _
  refine ⟨⟨F2.{v}, inferInstance, F2.{w}, inferInstance, inferInstance⟩, (0 : F2.{v}),
    (1 : F2.{v}), ?_⟩
  change algebraMap F2.{w} F2.{v} (Algebra.trace F2.{w} F2.{v} 0) ≠
    algebraMap F2.{w} F2.{v} (Algebra.trace F2.{w} F2.{v} 1)
  have h := (tower_eq_ker_and_trace (K := F2.{w}) (L := F2.{v}) 2 1 mem_zpowers (a := 0)
    finrank_eq_one F2.{w}).2
  rw [h, h, finrank_self, finrank_eq_one, Nat.sub_self, pow_zero, Module.End.one_apply,
    Module.End.one_apply]
  exact zero_ne_one

def source : Registration arena.{u, v, w} (type_of% @tower_eq_ker_and_trace.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tower_eq_ker_and_trace.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tower_eq_ker_and_trace.{u, v, w}) (Realization sig.{v, w}) Unit Unit where
  unitName := .str ``tower_eq_ker_and_trace "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree.Traces.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨L, _, E, _, _⟩ s => algebraMap E L (Algebra.trace E L s))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree
    definition := none
    coordinates := #[1, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn",
          "arg"]
      stateBinder := 18
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Traces

namespace Duality

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Gal(L/K))
    (fun _ => ℕ) (fun ⟨K, L, _, _, _, _⟩ => Submodule K L)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, L, _, _, _, σ⟩ s => (Algebra.traceForm K L).orthogonal
      (LinearMap.ker ((σ.toLinearMap - 1) ^ s))) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, _⟩ _ => ⊤) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [fL : Field L] [aKL : Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar K p] (σ : Gal(L/K))
    (_ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) {a : ℕ} (_ : finrank K L = p ^ a) (k : ℕ),
    r.readout () ⟨K, L, fK, fL, aKL, σ⟩ k =
      LinearMap.ker ((σ.toLinearMap - 1) ^ (finrank K L - k))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := h (K := F2.{u}) (L := F2.{v}) 2 1 mem_zpowers (a := 0) finrank_eq_one 1
  rw [finrank_eq_one, Nat.sub_self, ker_pow_zero] at h0
  exact top_ne_bot h0

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  have h := orthogonal_ker_sub_one_pow (K := F2.{u}) (L := F2.{v}) 2 1 mem_zpowers (a := 0)
    finrank_eq_one
  rw [finrank_eq_one] at h
  exact ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 1⟩, 0, 1, fun h0 =>
    top_ne_bot (((h 0).trans ker_pow_one).symm.trans (h0.trans ((h 1).trans ker_pow_zero)))⟩

def source : Registration arena.{u, v} (type_of% @orthogonal_ker_sub_one_pow.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orthogonal_ker_sub_one_pow.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orthogonal_ker_sub_one_pow.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``orthogonal_ker_sub_one_pow "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree.Duality.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, L, _, _, _, σ⟩ s => (Algebra.traceForm K L).orthogonal
      (LinearMap.ker ((σ.toLinearMap - 1) ^ s))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Duality

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.PrimePowerDegree
