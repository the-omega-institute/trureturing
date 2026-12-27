import D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.GaloisSubspaces.WordsOfLengthOne
import Reg.Support.UniverseSingleReadout

/-! Registrations for words, the shift and the Frobenius map. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open _root_.Reg.Support.GaloisSubspaces.WordsOfLengthOne (step_one)
open LeanInformationAudit
open Polynomial Module

universe u v

namespace Periods

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ R : Type u, Σ V : Type v, Σ _ : CommRing R, Σ _ : AddCommGroup V, Σ _ : Module R V,
    Module.End R V)
    (fun p => p.2.1) (fun _ => ℕ)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, S⟩ s => Function.minimalPeriod (fun w => w + S w) s)
      (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ (p : ℕ) [Fact p.Prime] {R : Type u} {V : Type v} [cR : CommRing R] [CharP R p]
      [gV : AddCommGroup V] [mV : Module R V] (S : Module.End R V) (w : V),
    (∀ i : ℕ, (fun w => w + S w)^[p ^ i] w = w ↔ (S ^ p ^ i) w = 0) ∧
      ∀ t : ℕ, (S ^ t) w ≠ 0 → (S ^ (t + 1)) w = 0 →
        r.readout () ⟨R, V, cR, gV, mV, S⟩ w = p ^ Nat.clog p (t + 1)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := (h 2 (R := F2.{u}) (V := F2.{v}) 0 1).2 0
    (by rw [pow_zero, Module.End.one_apply]; exact one_ne_zero) (by rw [zero_add, pow_one]; rfl)
  exact (pow_pos (by decide : 0 < 2) _).ne h0

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  let S : Module.End F2.{u} (F2.{v} × F2.{v}) := (LinearMap.snd F2.{u} F2.{v} F2.{v}).prod 0
  refine ⟨⟨F2.{u}, F2.{v} × F2.{v}, inferInstance, inferInstance, inferInstance, S⟩,
    ((0, 1) : F2.{v} × F2.{v}), ((0, 0) : F2.{v} × F2.{v}), fun h => ?_⟩
  change Function.minimalPeriod (fun w => w + S w) (0, 1) =
    Function.minimalPeriod (fun w => w + S w) (0, 0) at h
  have h0 : Function.IsFixedPt (fun w => w + S w) (0, 0) := by simp [Function.IsFixedPt, S]
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 h0,
    Function.minimalPeriod_eq_one_iff_isFixedPt] at h
  have h1 := congrArg Prod.fst h
  simp [S] at h1

def source : Registration arena.{u, v} (type_of% @periods_add_end.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@periods_add_end.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@periods_add_end.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``periods_add_end "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords.Periods.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨_, _, _, _, _, S⟩ s => Function.minimalPeriod
      (fun w => w + S w) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
    definition := none
    coordinates := #[2, 3, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Periods

namespace Chains

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ R : Type u, Σ V : Type v, Σ _ : Field R, Σ _ : AddCommGroup V, Σ _ : Module R V,
    Σ k : ℕ, (Fin k → R) →ₗ[R] V)
    (fun ⟨R, _, _, _, _, k, _⟩ => Fin k → R) (fun p => p.2.1)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨R, _, _, _, _, k, φ⟩ s => φ (shift R k s)) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, _, φ⟩ s => φ s) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {R : Type u} {V : Type v} [fR : Field R] [gV : AddCommGroup V] [mV : Module R V]
      {k : ℕ} (A : Module.End R V) (φ : (Fin k → R) →ₗ[R] V),
    (Function.Injective φ ∧ ∀ w, r.readout () ⟨R, V, fR, gV, mV, k, φ⟩ w = A (φ w)) ↔
      (∀ i : Fin k, (i : ℕ) = 0 → φ (Pi.single i 1) ≠ 0 ∧ A (φ (Pi.single i 1)) = 0) ∧
        ∀ i j : Fin k, (j : ℕ) + 1 = i → A (φ (Pi.single i 1)) = φ (Pi.single j 1)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := (h (R := F2.{u}) (V := F2.{v}) (k := 1) 0 (coord 0)).2
    ⟨fun i _ => ⟨by rw [Subsingleton.elim i 0, coord_apply, Pi.single_eq_same, map_one]
                    exact one_ne_zero, rfl⟩, fun i j hij => by omega⟩
  have h1 : (coord 0 (1 : Fin 1 → F2.{u}) : F2.{v}) = 0 := h0.2 1
  rw [coord_apply, Pi.one_apply, map_one] at h1
  exact one_ne_zero h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 2, coord 0⟩,
    (0 : Fin 2 → F2.{u}), (1 : Fin 2 → F2.{u}), fun h => ?_⟩
  change algebraMap F2.{u} F2.{v} (shift F2.{u} 2 0 0) =
    algebraMap F2.{u} F2.{v} (shift F2.{u} 2 1 0) at h
  exact zero_ne_one (α := F2.{u}) (algebraMap_bijective.1 h)

def source : Registration arena.{u, v} (type_of% @shift_intertwiner.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shift_intertwiner.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shift_intertwiner.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``shift_intertwiner "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords.Chains.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨R, _, _, _, _, k, φ⟩ s => φ (shift R k s))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
    definition := none
    coordinates := #[0, 1, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
          "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Chains

namespace Injections

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field L, Σ k : ℕ, ((Fin k → K) → L))
    (fun ⟨K, _, _, k, _⟩ => Fin k → K) (fun p => p.2.1)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, _, _, _, ψ⟩ s => ψ s ^ Nat.card K) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _⟩ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ (p : ℕ) [Fact p.Prime] (K : Type u) (L : Type v) [Field K] [fL : Field L] [Algebra K L]
    [Finite L] [CharP K p] (k : ℕ),
    ((∃ ψ : (Fin k → K) → L, Function.Injective ψ ∧
        ∀ w, ψ (w + shift K k w) = r.readout () ⟨K, L, fL, k, ψ⟩ w) ↔ k ≤ ordProj[p] (finrank K L))
            ∧
      ((∃ ψ : (Fin k → K) →ₗ[K] L, Function.Injective ψ ∧
        ∀ w, ψ (w + shift K k w) = ψ w ^ Nat.card K) ↔ k ≤ ordProj[p] (finrank K L)) ∧
      ((∃ φ : (Fin k → K) ≃ L, ∀ w, φ (w + shift K k w) = φ w ^ Nat.card K) ↔
        k = finrank K L ∧ ∃ a, k = p ^ a)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨ψ, hinj, hψ⟩ := (h 2 F2.{u} F2.{v} 1).1.2 (Nat.one_le_pow _ _ (by decide))
  have h0 : ∀ w, ψ (w + shift F2.{u} 1 w) = 0 := hψ
  have h1 := hinj ((h0 0).trans (h0 1).symm)
  have h2 : (0 : F2.{u}) + 0 = 1 + 0 := congrFun h1 0
  rw [add_zero, add_zero] at h2
  exact zero_ne_one h2

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨F2.{u}, F2.{v}, inferInstance, 1, coord 0⟩, (0 : Fin 1 → F2.{u}),
    (1 : Fin 1 → F2.{u}), fun h => ?_⟩
  change (coord 0 (0 : Fin 1 → F2.{u}) : F2.{v}) ^ Nat.card F2.{u} =
    (coord 0 (1 : Fin 1 → F2.{u}) : F2.{v}) ^ Nat.card F2.{u} at h
  rw [pow_natCard_eq, pow_natCard_eq] at h
  exact zero_ne_one (α := F2.{u}) (congrFun (coord_injective h) 0)

def source : Registration arena.{u, v} (type_of% @exists_injective_equivariant_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_injective_equivariant_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_injective_equivariant_iff.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``exists_injective_equivariant_iff "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords.Injections.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, _, _, _, ψ⟩ s => ψ s ^ Nat.card K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
    definition := none
    coordinates := #[2, 3, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Injections

namespace LinearImages

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Σ k : ℕ,
    (Fin k → K) →ₗ[K] L)
    (fun _ => ℕ) (fun ⟨_, L, _, _, _, _, _⟩ => Set L)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, _, _, _, _, k, ψ⟩ s => ψ '' {w | (shift K k ^ s) w = 0})
      (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [fL : Field L] [aKL : Algebra K L] [Finite L]
      {k : ℕ} (ψ : (Fin k → K) →ₗ[K] L) (_ : Function.Injective ψ)
    (_ : ∀ w, ψ (w + shift K k w) = ψ w ^ Nat.card K) (j : ℕ),
    r.readout () ⟨K, L, fK, fL, aKL, k, ψ⟩ j =
      {z | (fun z : L => z ^ Nat.card K - z)^[min j k] z = 0}

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := h (K := F2.{u}) (L := F2.{v}) (k := 0) 0 (Function.injective_of_subsingleton _)
    (fun _ => (pow_natCard_eq.{u, v} 0).symm) 0
  have h1 : (0 : F2.{v}) ∈
      {z | (fun z : F2.{v} => z ^ Nat.card F2.{u} - z)^[min 0 0] z = 0} := rfl
  rw [← h0] at h1
  exact h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨F2.{u}, F2.{v}, inferInstance, inferInstance, inferInstance, 1, coord 0⟩, 0, 1,
    fun h => ?_⟩
  change (coord 0 : (Fin 1 → F2.{u}) →ₗ[F2.{u}] F2.{v}) '' {w | (shift F2.{u} 1 ^ 0) w = 0} =
    (coord 0 : (Fin 1 → F2.{u}) →ₗ[F2.{u}] F2.{v}) '' {w | (shift F2.{u} 1 ^ 1) w = 0} at h
  have h1 : (coord 0 (1 : Fin 1 → F2.{u}) : F2.{v}) ∈
      (coord 0 : (Fin 1 → F2.{u}) →ₗ[F2.{u}] F2.{v}) '' {w | (shift F2.{u} 1 ^ 1) w = 0} :=
    ⟨1, by rw [Set.mem_ofPred_eq, pow_one]; exact add_eq_left.1 (step_one 1), rfl⟩
  rw [← h] at h1
  obtain ⟨w, hw, hw1⟩ := h1
  rw [Set.mem_ofPred_eq, pow_zero, Module.End.one_apply] at hw
  rw [hw] at hw1
  exact zero_ne_one (α := F2.{u}) (congrFun (coord_injective hw1) 0)

def source : Registration arena.{u, v} (type_of% @linear_equivariant_image.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@linear_equivariant_image.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linear_equivariant_image.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``linear_equivariant_image "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords.LinearImages.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨K, _, _, _, _, k, ψ⟩ s => ψ '' {w | (shift K k ^ s) w = 0})
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LinearImages

namespace PowerImages

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, Σ M : Type v, Σ _ : Monoid M, Σ _ : ℕ, ℕ)
    (fun p => p.2.1) (fun p => p.2.1)

private noncomputable def actual : Realization sig.{v} :=
  realize sig (fun _ ⟨p, _, _, q, j⟩ s => s ^ q ^ p ^ j) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{v} :=
  realize sig (fun _ ⟨_, _, _, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{v}
  Law r := ∀ {R : Type u} [CommRing R] {k : ℕ} (p : ℕ) [Fact p.Prime] [CharP R p] {M : Type v}
      [mM : Monoid M] {q : ℕ}
    (ψ : (Fin k → R) → M) (_ : Function.Injective ψ)
    (_ : ∀ w, ψ (w + shift R k w) = ψ w ^ q) (j : ℕ),
    ψ '' {w | (shift R k ^ p ^ j) w = 0} = {z ∈ Set.range ψ | r.readout () ⟨p, M, mM, q, j⟩ z = z}

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := h (R := F2.{u}) (k := 1) 2 (M := F2.{v}) (q := 2) (coord 0) coord_injective
    (fun w => by rw [step_one, pow_two_eq]) 0
  have h1 : (0 : F2.{v}) ∈ (coord 0 : (Fin 1 → F2.{u}) →ₗ[F2.{u}] F2.{v}) ''
      {w | (shift F2.{u} 1 ^ 2 ^ 0) w = 0} := ⟨0, map_zero _, map_zero _⟩
  rw [h0] at h1
  exact one_ne_zero (α := F2.{v}) h1.2

private theorem dependence : ObservationalDependence sig.{v} actual := by
  intro _
  refine ⟨⟨2, F2.{v}, inferInstance, 2, 0⟩, (0 : F2.{v}), (1 : F2.{v}), ?_⟩
  change (0 : F2.{v}) ^ 2 ^ 2 ^ 0 ≠ (1 : F2.{v}) ^ 2 ^ 2 ^ 0
  rw [pow_zero, pow_one, pow_two_eq, pow_two_eq]
  exact zero_ne_one

def source : Registration arena.{u, v} (type_of% @equivariant_image_pow.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equivariant_image_pow.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equivariant_image_pow.{u, v}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``equivariant_image_pow "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords.PowerImages.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨p, _, _, q, j⟩ s => s ^ q ^ p ^ j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
    definition := none
    coordinates := #[3, 6, 8, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PowerImages

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
