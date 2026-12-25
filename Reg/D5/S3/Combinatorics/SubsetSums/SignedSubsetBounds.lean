import D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.ULift
import Mathlib.Order.Lattice

/-! Source-bound audits of the retained directions in the size, failure, and attainment claims. -/

open _root_.D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds

universe u

noncomputable section

private instance liftedIntOrder : IsStrictOrderedRing (ULift.{u} ℤ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

private abbrev dirSig := signature Unit (fun _ => Ground) (fun _ => Finset Ground)

private def dirs : Realization dirSig :=
  realize dirSig (fun _ _ r => Finset.univ.erase r) (fun e => nomatch e)

private def noDirs : Realization dirSig :=
  realize dirSig (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem dirs_change :
    ∃ x y : Ground, Finset.univ.erase x ≠ Finset.univ.erase y := by
  refine ⟨0, 1, ?_⟩
  decide

namespace Bounds

private abbrev arena : Arena where
  signature := dirSig
  Law R := ∀ {K : Type u} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (u v : Ground → K) (r : Ground),
    (successfulSets u v).card ≤ 31 ∧ (successfulEdges u v r).card ≤ 42 ∧
    layers.card = 35 ∧ ((R.readout () () r).sigma starts).card = 50

private theorem bad : ¬ arena.{u}.Law noDirs := by
  intro h
  have hp := (h (0 : Ground → ULift.{u} ℤ) 0 0).2.2.2
  change ((∅ : Finset Ground).sigma starts).card = 50 at hp
  simp at hp

def source : Registration arena.{u} (type_of% @success_bounds.{u}) where
  actual := dirs
  bridge := Iff.rfl
  variation := ⟨success_bounds, noDirs, bad⟩
  sensitivity := sensitivity arena.Law dirs noDirs bad
  dependence := by
    intro ⟨⟩
    obtain ⟨x, y, h⟩ := dirs_change
    exact ⟨(), x, y, h⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@success_bounds.{u}) (Realization dirSig) Unit Unit where
  unitName := .str ``success_bounds "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dirSig (fun _ _ r => Finset.univ.erase r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bounds

namespace Directions

private abbrev arena : Arena where
  signature := dirSig
  Law R := ∀ {K : Type u} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (u v : Ground → K) (r a b : Ground),
    11 ≤ (∑ i ∈ R.readout () () r, missed u v i) + 3 * missed u v a ∧
    (a ≠ b → 2 ≤ missed u v a + missed u v b) ∧
    (missed u v a = 0 → a ≠ b → 3 ≤ missed u v b)

private theorem bad : ¬ arena.{u}.Law noDirs := by
  intro h
  obtain ⟨w, v, a, b, _, _, _, hsum, hsharp, _⟩ :=
    simultaneous_sharpness (K := ULift.{u} ℤ) 0
  have hbad := (h w v 0 a b).1
  change 11 ≤ (∑ i ∈ (∅ : Finset Ground), missed w v i) + 3 * missed w v a at hbad
  rw [Finset.sum_empty, zero_add] at hbad
  rw [hsum] at hsharp
  omega

def source : Registration arena.{u} (type_of% @direction_bounds.{u}) where
  actual := dirs
  bridge := Iff.rfl
  variation := ⟨direction_bounds, noDirs, bad⟩
  sensitivity := sensitivity arena.Law dirs noDirs bad
  dependence := by
    intro ⟨⟩
    obtain ⟨x, y, h⟩ := dirs_change
    exact ⟨(), x, y, h⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@direction_bounds.{u}) (Realization dirSig) Unit Unit where
  unitName := .str ``direction_bounds "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dirSig (fun _ _ r => Finset.univ.erase r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Directions

namespace Attainment

private abbrev arena : Arena where
  signature := dirSig
  Law R := ∀ {K : Type u} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (r : Ground),
    ∃ u v : Ground → K, ∃ a b : Ground, a ≠ b ∧
      (successfulSets u v).card = 31 ∧ (successfulEdges u v r).card = 42 ∧
      (∑ i ∈ R.readout () () r, missed u v i) = 8 ∧
      (∑ i ∈ Finset.univ.erase r, missed u v i) + 3 * missed u v a = 11 ∧
      missed u v a + missed u v b = 2 ∧
      (∃ p : Ground, r ≠ p ∧ ∀ i, missed u v i = if i = r ∨ i = p then 4 else 1)

private theorem bad : ¬ arena.{u}.Law noDirs := by
  intro h
  obtain ⟨w, v, a, b, hab, _, _, hsum, _⟩ := h (K := ULift.{u} ℤ) 0
  change (∑ i ∈ (∅ : Finset Ground), missed w v i) = 8 at hsum
  simp at hsum

def source : Registration arena.{u} (type_of% @simultaneous_sharpness.{u}) where
  actual := dirs
  bridge := Iff.rfl
  variation := ⟨simultaneous_sharpness, noDirs, bad⟩
  sensitivity := sensitivity arena.Law dirs noDirs bad
  dependence := by
    intro ⟨⟩
    obtain ⟨x, y, h⟩ := dirs_change
    exact ⟨(), x, y, h⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@simultaneous_sharpness.{u}) (Realization dirSig) Unit Unit where
  unitName := .str ``simultaneous_sharpness "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dirSig (fun _ _ r => Finset.univ.erase r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attainment

end

end Reg.D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds
