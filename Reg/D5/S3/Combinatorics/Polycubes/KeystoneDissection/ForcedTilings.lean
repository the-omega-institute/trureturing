import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import Reg.Support.UniverseSingleReadout

/-! Registrations for the regions with exactly one tiling by unit chairs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
  (one_mem_block mem_double zero_mem_notched
  zero_notMem_notched isTiling_notched not_isTiling_empty)

namespace IsHierarchicalDissectionIff

private abbrev sig : Signature :=
  signature (Σ d : ℕ, Σ _ : ℕ, Cell d) (fun _ => ℕ) (fun p => Set (Set (Cell p.1)))

private def actual : Realization sig :=
  realize sig
    (fun _ p j => double^[j] '' (dissect^[p.2.1 - j] {notched p.2.2}))
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) (k : ℕ) {o : Cell d} (_ : o ∈ block d)
    {T : ℕ → Set (Set (Cell d))},
    IsHierarchicalDissection k o T ↔ ∀ j ≤ k, T j = r.readout () ⟨d, k, o⟩ j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (isHierarchicalDissection_iff (d := 1) one_pos 0 (one_mem_block 1)
    (T := fun j => double^[j] '' (dissect^[0 - j] {notched 1}))).2 fun _ _ => rfl
  have h1 := (law one_pos 0 (one_mem_block 1)).1 h 0 le_rfl
  have h2 := h.top
  rw [h1] at h2
  exact (singleton_ne_empty _).symm h2

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0, 1⟩, 0, 1, fun h => ?_⟩
  have h : double^[0] '' ({notched 1} : Set (Set (Cell 1))) = double^[1] '' {notched 1} := h
  rw [image_singleton, image_singleton, singleton_eq_singleton_iff] at h
  have h1 : (1 : Cell 1) ∈ double (notched 1) := by
    rw [mem_double]
    convert zero_mem_notched using 1
    exact funext fun _ => by norm_num
  have h2 : notched (1 : Cell 1) = double (notched 1) := h
  rw [← h2] at h1
  exact h1.2 rfl

def source : Registration arena (type_of% @isHierarchicalDissection_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isHierarchicalDissection_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isHierarchicalDissection_iff) (Realization sig) Unit Unit where
  unitName := .str ``isHierarchicalDissection_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig
    (fun _ p j => double^[j] '' (dissect^[p.2.1 - j] {notched p.2.2}))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsHierarchicalDissectionIff

namespace IsTilingIterateDoubleNotchedIff

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun p => Cell p.1) (fun p => Set (Set (Cell p.1)))

private def actual : Realization sig :=
  realize sig (fun _ p o => dissect^[p.2] {notched o}) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) {k : ℕ} (_ : d ≠ 2 ∨ k ≤ 1) {o : Cell d}
    (_ : o ∈ block d) {τ : Set (Set (Cell d))},
    IsTiling τ (double^[k] (notched o)) ↔ τ = r.readout () ⟨d, k⟩ o

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (d := 1) one_pos (k := 0) (Or.inr (Nat.zero_le _)) (one_mem_block 1)).1
    (isTiling_notched (one_mem_block 1))
  exact (singleton_ne_empty _) h

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, fun h => ?_⟩
  have h : ({notched 0} : Set (Set (Cell 1))) = {notched 1} := h
  exact zero_notMem_notched ((singleton_eq_singleton_iff.1 h).symm ▸ zero_mem_notched)

def source : Registration arena (type_of% @isTiling_iterate_double_notched_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isTiling_iterate_double_notched_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isTiling_iterate_double_notched_iff) (Realization sig) Unit Unit where
  unitName := .str ``isTiling_iterate_double_notched_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p o => dissect^[p.2] {notched o}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsTilingIterateDoubleNotchedIff

namespace IsTilingOrthantIff

private abbrev sig : Signature :=
  signature ℕ (fun _ => ℕ) (fun d => Set (Set (Cell d)))

private def actual : Realization sig :=
  realize sig (fun _ d k => dissect^[k] {notched (1 : Cell d)}) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) (_ : d ≠ 2),
    Monotone (fun k => dissect^[k] {notched (1 : Cell d)}) ∧
      ∀ τ : Set (Set (Cell d)), IsTiling τ {x : Cell d | ∀ i, 0 ≤ x i} ↔
        τ = ⋃ k, r.readout () d k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := ((law (d := 1) one_pos (by decide)).2 ∅).2 iUnion_empty.symm
  exact not_isTiling_empty (R := {x : Cell 1 | ∀ i, 0 ≤ x i}) ⟨0, fun _ => le_rfl⟩ h

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, 0, 1, fun h => ?_⟩
  have h : ({notched 1} : Set (Set (Cell 1))) = dissect {notched 1} := h
  have h1 : ((2 : ℤ) • (0 : Cell 1) + 1) +ᵥ notched (1 : Cell 1) ∈ dissect {notched (1 : Cell 1)} :=
    ⟨0, 1, one_mem_block 1, zero_vadd _ _, Or.inl rfl⟩
  rw [← h] at h1
  have h2 : (0 : Cell 1) ∈ ((2 : ℤ) • (0 : Cell 1) + 1) +ᵥ notched (1 : Cell 1) :=
    (mem_singleton_iff.1 h1).symm ▸ zero_mem_notched
  obtain ⟨y, hy, he⟩ := h2
  have h3 : (2 : ℤ) * 0 + 1 + y 0 = 0 := congrFun he 0
  have h4 := hy.1 0
  omega

def source : Registration arena (type_of% @isTiling_orthant_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isTiling_orthant_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isTiling_orthant_iff) (Realization sig) Unit Unit where
  unitName := .str ``isTiling_orthant_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig
    (fun _ d k => dissect^[k] {notched (1 : Cell d)})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsTilingOrthantIff

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
