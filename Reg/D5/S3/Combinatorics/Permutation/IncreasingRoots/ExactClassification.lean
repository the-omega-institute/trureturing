import D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound profile readouts for realization and upward closure. -/

namespace Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification

open _root_.D5.S3.Combinatorics.Permutation.IncreasingRoots
open _root_.D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Equiv.Perm (Fin n)) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ π => RootProfile π) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun a => nomatch a)

private abbrev shapeArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 0 < n → ∀ (U : Set ℕ),
    U ⊆ {k | 1 < k ∧ k < n ∧ k ∣ n} → ∀ (w : Shape), Shape.length w = n →
      (∀ k, (1 < k ∧ k < n ∧ k ∣ n) → (Shape.cutCount w (n / k) ≤ k ↔ k ∈ U)) →
        ∃ π : Equiv.Perm (Fin n), R.readout () n π = U

private abbrev principalArena : Arena where
  signature := signature
  Law R := ∀ {n d : ℕ}, 0 < n → 0 < d → d ∣ n → ∀ (U : Set ℕ),
    U ⊆ {k | 1 < k ∧ k < n ∧ k ∣ n} →
      (∀ k, (1 < k ∧ k < n ∧ k ∣ n) → (d ∣ k ↔ k ∈ U)) →
        ∃ π : Equiv.Perm (Fin n), R.readout () n π = U

private def exampleShape : Shape := ⟨[7, 1], 4⟩

private theorem exampleShape_length : exampleShape.length = 12 := by decide

private def exampleShapeProfile : Set ℕ := {k | k ∈ exampleShape.profile 12}

private theorem three_mem_exampleShapeProfile : 3 ∈ exampleShapeProfile := by
  change 3 ∈ exampleShape.profile 12
  decide

private theorem shape_rejected_law : ¬ shapeArena.Law rejected := by
  intro law
  have hmem (k : ℕ) : k ∈ exampleShapeProfile ↔
      (1 < k ∧ k < 12 ∧ k ∣ 12) ∧ Shape.cutCount exampleShape (12 / k) ≤ k := by
    change k ∈ Shape.profile 12 exampleShape ↔ _
    simp only [Shape.profile, List.mem_filter, decide_eq_true_eq, proper_mem]
  have hU : exampleShapeProfile ⊆ {k | 1 < k ∧ k < 12 ∧ k ∣ 12} := by
    intro k hk
    exact ((hmem k).mp hk).1
  have hscore (k : ℕ) (hk : 1 < k ∧ k < 12 ∧ k ∣ 12) :
      Shape.cutCount exampleShape (12 / k) ≤ k ↔ k ∈ exampleShapeProfile :=
    ⟨fun h => (hmem k).mpr ⟨hk, h⟩, fun h => ((hmem k).mp h).2⟩
  obtain ⟨π, hπ⟩ := @law 12 (by decide) exampleShapeProfile hU exampleShape
    exampleShape_length hscore
  change (∅ : Set ℕ) = exampleShapeProfile at hπ
  exact Set.notMem_empty 3 (hπ.symm ▸ three_mem_exampleShapeProfile)

private def principalProfile : Set ℕ := {k | (1 < k ∧ k < 12 ∧ k ∣ 12) ∧ 2 ∣ k}

private theorem principal_rejected_law : ¬ principalArena.Law rejected := by
  intro law
  have hU : principalProfile ⊆ {k | 1 < k ∧ k < 12 ∧ k ∣ 12} := by
    intro k hk
    exact hk.1
  have hprincipal (k : ℕ) (hk : 1 < k ∧ k < 12 ∧ k ∣ 12) :
      2 ∣ k ↔ k ∈ principalProfile := by
    change 2 ∣ k ↔ (1 < k ∧ k < 12 ∧ k ∣ 12) ∧ 2 ∣ k
    exact ⟨fun h => ⟨hk, h⟩, And.right⟩
  obtain ⟨π, hπ⟩ := @law 12 2 (by decide) (by decide) (by decide) principalProfile hU hprincipal
  change (∅ : Set ℕ) = principalProfile at hπ
  have htwo : 2 ∈ principalProfile := by
    change (1 < (2 : ℕ) ∧ 2 < 12 ∧ 2 ∣ 12) ∧ 2 ∣ 2
    decide
  exact Set.notMem_empty 2 (hπ.symm ▸ htwo)

private def emptyShape : Shape := ⟨List.replicate 12 1, 0⟩

private theorem emptyShape_length : emptyShape.length = 12 := by decide

private theorem profile_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨12, shapePermutation 12 exampleShape exampleShape_length,
    shapePermutation 12 emptyShape emptyShape_length, ?_⟩
  change RootProfile (shapePermutation 12 exampleShape exampleShape_length) ≠
    RootProfile (shapePermutation 12 emptyShape emptyShape_length)
  have hn : 0 < (12 : ℕ) := by decide
  rw [shape_profile hn exampleShape exampleShape_length, shape_profile hn emptyShape emptyShape_length]
  intro heq
  change exampleShapeProfile = {k | k ∈ emptyShape.profile 12} at heq
  have hnot : 3 ∉ {k | k ∈ emptyShape.profile 12} := by
    change 3 ∉ emptyShape.profile 12
    decide
  exact hnot (heq ▸ three_mem_exampleShapeProfile)

def realizeShapeSourceRegistration : Registration shapeArena (type_of% @realize_shape) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@realize_shape, rejected, shape_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    shapeArena.Law actual rejected shape_rejected_law
  dependence := profile_dependence

def realizePrincipalSourceRegistration :
    Registration principalArena (type_of% @realize_principal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@realize_principal, rejected, principal_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    principalArena.Law actual rejected principal_rejected_law
  dependence := profile_dependence

def realizeShapeRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@realize_shape) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification.realize_shape.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification.realizeShapeSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨shapeArena⟩
  objectArena := .source ⟨shapeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shapeArena ⟨realizeShapeSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ π => RootProfile π) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  -- Match the conclusion on the raw compiled type before reporting the binding as validated.
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def realizePrincipalRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@realize_principal) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification.realize_principal.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification.realizePrincipalSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨principalArena⟩
  objectArena := .source ⟨principalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source principalArena ⟨realizePrincipalSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ π => RootProfile π) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  -- Match the conclusion on the raw compiled type before reporting the binding as validated.
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def rejectedUpset : Realization signature :=
  realize signature (fun _ _ _ => Set.univ) (fun a => nomatch a)

private abbrev upsetArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 0 < n → ∀ π : Equiv.Perm (Fin n),
    ProperDivisorUpset n (R.readout () n π)

private theorem upset_rejected_law : ¬ upsetArena.Law rejectedUpset := by
  intro law
  have h := (law (n := 1) (by decide) (Equiv.refl _)).1
    (show 1 ∈ (Set.univ : Set ℕ) from trivial)
  exact (Nat.lt_irrefl 1) h.1

def upsetSourceRegistration : Registration upsetArena (type_of% @actual_upset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_upset, rejectedUpset, upset_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    upsetArena.Law actual rejectedUpset upset_rejected_law
  dependence := profile_dependence

def upsetRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@actual_upset) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification.actual_upset.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification.upsetSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨upsetArena⟩
  objectArena := .source ⟨upsetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source upsetArena ⟨upsetSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ π => RootProfile π) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  -- Match the conclusion on the raw compiled type before reporting the binding as validated.
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
