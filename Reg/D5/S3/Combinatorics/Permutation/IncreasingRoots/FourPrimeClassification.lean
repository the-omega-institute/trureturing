import D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound profile readout on permutations of length four times an odd prime. -/

namespace Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification

open _root_.D5.S3.Combinatorics.Permutation.IncreasingRoots
open _root_.D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification (ProperDivisorUpset)
open _root_.D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun q => Equiv.Perm (Fin (4 * q))) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ π => RootProfile π) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {q : ℕ}, q.Prime → Odd q → ∀ {U : Set ℕ}, ProperDivisorUpset (4 * q) U →
    ∃ π : Equiv.Perm (Fin (4 * q)), R.readout () q π = U

private def fullProfile : Set ℕ := {k | 1 < k ∧ k < 4 * 3 ∧ k ∣ 4 * 3}

private theorem fullProfile_upset : ProperDivisorUpset (4 * 3) fullProfile := by
  constructor
  · intro k hk
    exact hk
  · intro a b ha hb hab
    exact hb

private theorem two_mem_fullProfile : 2 ∈ fullProfile := by
  change 1 < 2 ∧ 2 < 4 * 3 ∧ 2 ∣ 4 * 3
  decide

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨π, hπ⟩ := law (by decide : Nat.Prime 3) (by exact ⟨1, rfl⟩) fullProfile_upset
  change (∅ : Set ℕ) = fullProfile at hπ
  exact Set.notMem_empty 2 (hπ.symm ▸ two_mem_fullProfile)

def sourceRegistration : Registration arena (type_of% @all_upsets_four_mul_prime) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@all_upsets_four_mul_prime, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    have h3 : Odd 3 := ⟨1, rfl⟩
    have hempty : ProperDivisorUpset (4 * 3) (∅ : Set ℕ) := by
      constructor
      · intro k hk
        exact (Set.notMem_empty k hk).elim
      · intro a b ha hb hab
        exact (Set.notMem_empty a ha).elim
    obtain ⟨π, hπ⟩ := all_upsets_four_mul_prime (by decide : Nat.Prime 3) h3 hempty
    obtain ⟨σ, hσ⟩ := all_upsets_four_mul_prime (by decide : Nat.Prime 3) h3 fullProfile_upset
    refine ⟨3, π, σ, ?_⟩
    change RootProfile π ≠ RootProfile σ
    rw [hπ, hσ]
    intro h
    exact Set.notMem_empty 2 (h.symm ▸ two_mem_fullProfile)

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@all_upsets_four_mul_prime) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification.all_upsets_four_mul_prime.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ π => RootProfile π) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification
