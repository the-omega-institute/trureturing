import D5.S3.Combinatorics.GroupActions.AffinePairs.SixBitWords
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the maps, groups and mean loads of six-bit words. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.SixBitWords

open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.SixBitWords
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open MulAction QuadraticAlgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

namespace Digits

private abbrev sig : Signature :=
  signature (Fin 64)
    (fun _ => Fin 64) (fun _ => Fin 3 → Scalar)

private def actual : Realization sig :=
  realize sig (fun _ a w => digits (recentred a w))
    (fun e => nomatch e)

/-- A digit vector that vanishes for every word. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    (∀ a b : Fin 64, digits (a ^^^ b) = digits a + digits b) ∧
    (∀ a w : Fin 64, r.readout () a w = (ω : Scalar) • (digits w - digits a) + digits a) ∧
    ∀ p : Fin 64 × Fin 64, wordLoad p = load (digits p.1, digits p.2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact absurd (congrFun (h.2.1 1 1) 0) (by decide +kernel)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨0, 0, 1, fun e => absurd ((recentred 0).injective (digits.injective e)) (by decide)⟩

def source : Registration arena (type_of% @digits_recentred) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@digits_recentred, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@digits_recentred) (Realization sig) Unit Unit where
  unitName := .str ``digits_recentred "__information_unit"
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
  readout := some (realize sig (fun _ a w => digits (recentred a w))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.SixBitWords
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Digits

namespace Groups

private abbrev sig : Signature :=
  signature (Equiv.Perm (Fin 64))
    (fun _ => Fin 64) (fun _ => Fin 3 → Scalar)

private def actual : Realization sig :=
  realize sig (fun _ g w => digits (g w))
    (fun e => nomatch e)

/-- A digit vector that vanishes for every word. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ((∀ g, g ∈ Subgroup.closure (Set.range recentred) ↔
        ∃ (u : Scalarˣ) (t : Fin 3 → Scalar), ∀ w, r.readout () g w = u • digits w + t) ∧
      Nat.card (Subgroup.closure (Set.range recentred)) = 192 ∧
      Nat.card (orbitRel.Quotient (Subgroup.closure (Set.range recentred))
        (Fin 64 × Fin 64)) = 22) ∧
    ((∀ g, g ∈ Subgroup.closure (Set.range recentred ∪ digitRotations) ↔
        ∃ (u : Fin 3 → Scalarˣ) (t : Fin 3 → Scalar), ∀ w, digits (g w) = u • digits w + t) ∧
      Nat.card (Subgroup.closure (Set.range recentred ∪ digitRotations)) = 1728 ∧
      Nat.card (orbitRel.Quotient (Subgroup.closure (Set.range recentred ∪ digitRotations))
        (Fin 64 × Fin 64)) = 8) ∧
    ((∀ g, g ∈ Subgroup.closure (Set.range recentred ∪ (digitRotations ∪ digitPermutations)) ↔
        ∃ h ∈ monomialGroup Scalar (Fin 3), ∃ t : Fin 3 → Scalar,
          ∀ w, digits (g w) = h (digits w) + t) ∧
      Nat.card (Subgroup.closure (Set.range recentred ∪ (digitRotations ∪ digitPermutations))) =
        10368 ∧
      Nat.card (orbitRel.Quotient
        (Subgroup.closure (Set.range recentred ∪ (digitRotations ∪ digitPermutations)))
        (Fin 64 × Fin 64)) = 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨u, t, e⟩ := (h.1.1 1).1 (Subgroup.one_mem _)
  have h1 : u • digits 0 = u • digits 1 := add_right_cancel ((e 0).symm.trans (e 1))
  exact absurd (digits.injective (smul_left_cancel u h1)) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨1, 0, 1, fun e => absurd (digits.injective e) (by decide)⟩

def source : Registration arena (type_of% @word_groups) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@word_groups, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_groups) (Realization sig) Unit Unit where
  unitName := .str ``word_groups "__information_unit"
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
  readout := some (realize sig (fun _ g w => digits (g w))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.SixBitWords
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "body", "arg", "arg", "body", "arg", "body", "body",
        "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Groups

namespace MeanLoad

private abbrev sig : Signature :=
  signature Unit
    (fun _ => Fin 64 × Fin 64) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ q => wordLoad q)
    (fun e => nomatch e)

/-- A load that vanishes for every pair. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ (Γ : Subgroup (Equiv.Perm (Fin 64))) (_ : ∀ a, recentred a ∈ Γ) (p : Fin 64 × Fin 64),
      open Classical in
      2 * ∑ q with q ∈ orbit Γ p, r.readout () () q = 9 * Nat.card (orbit Γ p)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨s, h1⟩ : ∃ s : Finset (Fin 64 × Fin 64), 2 * ∑ q ∈ s, rejected.readout () () q =
      9 * Nat.card (orbit (⊤ : Subgroup (Equiv.Perm (Fin 64))) ((0, 0) : Fin 64 × Fin 64)) :=
    ⟨_, h ⊤ (fun _ => Subgroup.mem_top _) (0, 0)⟩
  have : Nonempty (orbit (⊤ : Subgroup (Equiv.Perm (Fin 64))) ((0, 0) : Fin 64 × Fin 64)) :=
    ⟨⟨_, mem_orbit_self _⟩⟩
  rw [show rejected.readout () () = fun _ => 0 from rfl, Finset.sum_const_zero, mul_zero] at h1
  exact (Nat.mul_pos (Nat.succ_pos 8) Nat.card_pos).ne h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), (63, 0), (42, 63), fun e => absurd (show (0 : ℕ) = 9 from e) (by decide)⟩

def source : Registration arena (type_of% @word_load_mean) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@word_load_mean, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_load_mean) (Realization sig) Unit Unit where
  unitName := .str ``word_load_mean "__information_unit"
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
  readout := some (realize sig (fun _ _ q => wordLoad q)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.SixBitWords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MeanLoad

end Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.SixBitWords
