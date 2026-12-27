import D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.GaloisSubspaces.TrivialGaloisExtension
import Reg.Support.GaloisSubspaces.WordsOfLengthOne
import Reg.Support.UniverseSingleReadout

/-! Registrations for corner cubes and the iterates of `z ↦ z ^ 2 + z`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.GaloisSubspaces.TrivialGaloisExtension
open _root_.Reg.Support.GaloisSubspaces.WordsOfLengthOne (step_one)
open LeanInformationAudit
open Polynomial Module
open _root_.D5.S1.Digit.Admissibility.GrayCodeBinaryRecurrenceClosedForm (gray)

universe u v

namespace Digits

private abbrev sig : Signature :=
  signature ℕ
    (fun p => Fin (2 ^ p)) (fun p => Fin p → ZMod 2)

private noncomputable def actual : Realization sig :=
  realize sig (fun _ p s => bits p s) (fun e => nomatch e)

private noncomputable def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ (ι : Type u) (L : ℕ),
    (Function.Bijective fun x : Fin (2 ^ L) => r.readout () L x) ∧
      (∀ x < 2 ^ L, gray x < 2 ^ L ∧
        bits L (gray x) = bits L x + shift (ZMod 2) L (bits L x)) ∧
      (∀ x < 2 ^ L, ∀ k, (shift (ZMod 2) L ^ k) (bits L x) = 0 ↔ x < 2 ^ k) ∧
      ∀ (x : ι → Fin (2 ^ L)) (i : ι), ((cornerStep x i).rev : ℕ) = gray (x i).rev

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h PUnit 1).1.1 (a₁ := 0) (a₂ := 1) rfl
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, (0 : Fin 2), (1 : Fin 2), fun h => ?_⟩
  exact absurd ((gray_bits PUnit.{1} 1).1.1 h) (by decide)

def source : Registration arena.{u} (type_of% @gray_bits.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gray_bits.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gray_bits.{u}) (Realization sig) Unit Unit where
  unitName := .str ``gray_bits "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes.Digits.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s => bits p s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Digits

namespace Shells

private abbrev sig : Signature :=
  signature ℕ
    (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization sig :=
  realize sig (fun _ p s => (cornerCube (Fin 3) p (s + 1) \ cornerCube (Fin 3) p s).ncard)
      (fun e => nomatch e)

private noncomputable def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {L k : ℕ} (_ : k < L),
    r.readout () L k = 7 * 8 ^ k ∧
      ∀ u : ℤ × ℤ × ℤ, BareChair.cell (2 ^ k) u ↔
        ∃ x ∈ cornerCube (Fin 3) L (k + 1) \ cornerCube (Fin 3) L k,
          (x 0 : ℤ) = 2 ^ L - 2 ^ (k + 1) + u.1 ∧ (x 1 : ℤ) = 2 ^ L - 2 ^ (k + 1) + u.2.1 ∧
            (x 2 : ℤ) = 2 ^ L - 2 ^ (k + 1) + u.2.2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h (L := 1) (k := 0) Nat.one_pos).1
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨2, 0, 1, ?_⟩
  change (cornerCube (Fin 3) 2 (0 + 1) \ cornerCube (Fin 3) 2 0).ncard ≠
    (cornerCube (Fin 3) 2 (1 + 1) \ cornerCube (Fin 3) 2 1).ncard
  rw [(cornerCube_shell (by decide)).1, (cornerCube_shell (by decide)).1]
  decide

def source : Registration arena (type_of% @cornerCube_shell) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cornerCube_shell, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cornerCube_shell) (Realization sig) Unit Unit where
  unitName := .str ``cornerCube_shell "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes.Shells.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s =>
      (cornerCube (Fin 3) p (s + 1) \ cornerCube (Fin 3) p s).ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Shells

namespace Images

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ _ : Type u, Σ F : Type v, Σ _ : Field F, Σ _ : Algebra (ZMod 2) F, Σ L : ℕ,
    (Fin L → ZMod 2) →ₗ[ZMod 2] F)
    (fun _ => ℕ) (fun ⟨ι, F, _, _, _, _⟩ => Set (ι → F))

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨ι, _, _, _, L, φ⟩ s => cornerMap φ '' cornerCube ι L s) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {ι : Type u} {F : Type v} [fF : Field F] [aF : Algebra (ZMod 2) F] {L : ℕ}
      (φ : (Fin L → ZMod 2) →ₗ[ZMod 2] F) (_ : Function.Bijective φ)
    (_ : ∀ w, φ (w + shift (ZMod 2) L w) = φ w ^ 2),
    Function.Bijective (cornerMap (ι := ι) φ) ∧
      (∀ (x : ι → Fin (2 ^ L)) (i : ι),
        cornerMap φ x i = φ (bits L (x i)) + φ fun _ => 1) ∧
      (∀ k, r.readout () ⟨ι, F, fF, aF, L, φ⟩ k =
        {z | ∀ i, (fun z : F => z ^ 2 + z)^[k] (z i) = 0}) ∧
      (∀ j, cornerMap φ '' cornerCube ι L (2 ^ j) = {z | ∀ i, z i ^ 2 ^ 2 ^ j = z i}) ∧
      cornerMap φ '' cornerCube ι L (L - 1) = {z | ∀ i, Algebra.trace (ZMod 2) F (z i) = 0} ∧
      ∀ x : ι → Fin (2 ^ L), cornerMap φ (cornerStep x) = cornerMap φ x ^ 2

private theorem digit_step (w : Fin 1 → ZMod 2) :
    digit.{v} (w + shift (ZMod 2) 1 w) = digit w ^ 2 := by
  rw [step_one, pow_two_eq]

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := (h (ι := PUnit) digit.{v} digit_bijective digit_step).2.2.1 0
  have h1 : (0 : PUnit.{u + 1} → F2.{v}) ∈
      {z | ∀ i, (fun z : F2.{v} => z ^ 2 + z)^[0] (z i) = 0} := fun _ => rfl
  rw [← h0] at h1
  exact h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨PUnit, F2.{v}, inferInstance, inferInstance, 1, digit⟩, 0, 1, fun h => ?_⟩
  change cornerMap digit.{v} '' cornerCube PUnit.{u + 1} 1 0 =
    cornerMap digit.{v} '' cornerCube PUnit.{u + 1} 1 1 at h
  have h0 := (cornerMap_image (ι := PUnit.{u + 1}) digit.{v} digit_bijective digit_step).2.2.1
  rw [h0, h0] at h
  have h1 : (1 : PUnit.{u + 1} → F2.{v}) ∈
      {z | ∀ i, (fun z : F2.{v} => z ^ 2 + z)^[1] (z i) = 0} := fun _ => by
    change (1 : F2.{v}) ^ 2 + 1 = 0
    rw [one_pow]
    exact CharTwo.add_self_eq_zero 1
  rw [← h] at h1
  exact one_ne_zero (α := F2.{v}) (h1 PUnit.unit)

def source : Registration arena.{u, v} (type_of% @cornerMap_image.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cornerMap_image.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cornerMap_image.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``cornerMap_image "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes.Images.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨ι, _, _, _, L, φ⟩ s => cornerMap φ '' cornerCube ι L s)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
          "fn", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Images

namespace Values

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ L : ℕ, Σ M : Type v, Σ _ : Monoid M, Σ _ : ℕ, ((ι → Fin (2 ^ L)) → M))
    (fun ⟨ι, L, _, _, _, _⟩ => ι → Fin (2 ^ L)) (fun ⟨_, _, M, _, _, _⟩ => M)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, j, Ψ⟩ s => Ψ s ^ 2 ^ 2 ^ j) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {ι : Type u} {L : ℕ} {M : Type v} [mM : Monoid M] {k j : ℕ} (_ : k ≤ 2 ^ j)
    (Ψ : (ι → Fin (2 ^ L)) → M) (_ : ∀ x ∈ cornerCube ι L k, Ψ (cornerStep x) = Ψ x ^ 2)
    {x : ι → Fin (2 ^ L)} (_ : x ∈ cornerCube ι L k),
    r.readout () ⟨ι, L, M, mM, j, Ψ⟩ x = Ψ x

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := h (ι := PUnit) (L := 0) (M := F2.{v}) (k := 0) (j := 0) (Nat.zero_le _)
    (fun _ => 0) (fun _ _ => (zero_pow two_ne_zero).symm) (x := fun _ => 0) (fun _ => Nat.zero_le _)
  exact one_ne_zero (α := F2.{v}) h0

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  let Ψ : (PUnit.{u + 1} → Fin (2 ^ 1)) → F2.{v} := fun x => if x PUnit.unit = 0 then 0 else 1
  refine ⟨⟨PUnit, 1, F2.{v}, inferInstance, 0, Ψ⟩, fun _ => (0 : Fin 2), fun _ => (1 : Fin 2), fun h
      => ?_⟩
  exact zero_ne_one ((pow_two_eq (0 : F2.{v})).symm.trans (h.trans (pow_two_eq (1 : F2.{v}))))

def source : Registration arena.{u, v} (type_of% @corner_matching_pow.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@corner_matching_pow.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corner_matching_pow.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``corner_matching_pow "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes.Values.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨_, _, _, _, j, Ψ⟩ s => Ψ s ^ 2 ^ 2 ^ j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
    definition := none
    coordinates := #[0, 1, 2, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Values

namespace Matchings

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ F : Type v, Σ _ : Field F, Σ L : ℕ, ((ι → Fin (2 ^ L)) → ι → F))
    (fun ⟨ι, _, _, L, _⟩ => ι → Fin (2 ^ L)) (fun ⟨ι, F, _, _, _⟩ => ι → F)

private noncomputable def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, Ψ⟩ s => Ψ s ^ 2) (fun e => nomatch e)

private noncomputable def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, _, _⟩ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r := ∀ {ι : Type u} {F : Type v} [fF : Field F] [Algebra (ZMod 2) F] {L : ℕ} [Finite F]
      [Nonempty ι] {k : ℕ} (_ : k ≤ L),
    ((∃ Ψ : (ι → Fin (2 ^ L)) → ι → F, Set.InjOn Ψ (cornerCube ι L k) ∧
        ∀ x ∈ cornerCube ι L k, Ψ (cornerStep x) = r.readout () ⟨ι, F, fF, L, Ψ⟩ x) ↔
      k ≤ ordProj[2] (finrank (ZMod 2) F)) ∧
    ((∃ χ : (Fin L → ZMod 2) →ₗ[ZMod 2] F, Set.InjOn (cornerMap χ) (cornerCube ι L k) ∧
        ∀ x ∈ cornerCube ι L k, cornerMap χ (cornerStep x) = cornerMap χ x ^ 2) ↔
      k ≤ ordProj[2] (finrank (ZMod 2) F))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨Ψ, hinj, hΨ⟩ := (h (ι := PUnit) (F := F2.{v}) (L := 1) (k := 1) le_rfl).1.2
    (Nat.one_le_pow _ _ (by decide))
  have hmem : ∀ x : PUnit.{u + 1} → Fin (2 ^ 1), x ∈ cornerCube PUnit 1 1 := fun _ _ =>
    Nat.zero_le _
  have h0 : ∀ x : PUnit.{u + 1} → Fin (2 ^ 1), Ψ (cornerStep x) = 0 := fun x => hΨ x (hmem x)
  have h1 := hinj (hmem _) (hmem _) ((h0 fun _ => 0).trans (h0 fun _ => 1).symm)
  exact absurd (congrFun h1 PUnit.unit) (by decide)

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  let Ψ : (PUnit.{u + 1} → Fin (2 ^ 1)) → PUnit.{u + 1} → F2.{v} := fun x _ =>
    if x PUnit.unit = 0 then 0 else 1
  refine ⟨⟨PUnit, F2.{v}, inferInstance, 1, Ψ⟩, fun _ => (0 : Fin 2), fun _ => (1 : Fin 2),
    fun h => ?_⟩
  have h0 : (0 : F2.{v}) ^ 2 = (1 : F2.{v}) ^ 2 := congrFun h PUnit.unit
  rw [pow_two_eq, pow_two_eq] at h0
  exact zero_ne_one h0

def source : Registration arena.{u, v} (type_of% @exists_corner_matching_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_corner_matching_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_corner_matching_iff.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``exists_corner_matching_iff "__information_unit"
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes.Matchings.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ ⟨_, _, _, _, Ψ⟩ s => Ψ s ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
    definition := none
    coordinates := #[0, 1, 4, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
          "arg", "fn", "arg", "arg", "body", "arg", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Matchings

end Reg.D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
