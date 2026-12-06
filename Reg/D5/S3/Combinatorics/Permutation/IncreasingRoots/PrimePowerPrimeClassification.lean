import D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound profile readout on permutations of prime-power-times-prime length. -/

namespace Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification

open _root_.D5.S3.Combinatorics.Permutation.IncreasingRoots
open _root_.D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification (ProperDivisorUpset)
open _root_.D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, Σ _ : ℕ, ℕ)
    (fun params => Equiv.Perm (Fin (params.1 ^ params.2.2 * params.2.1)))
    (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ π => RootProfile π) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p q a : ℕ}, p.Prime → q.Prime → p ≠ q → 1 ≤ a →
    ∀ {U : Set ℕ}, ProperDivisorUpset (p ^ a * q) U →
      ∃ π : Equiv.Perm (Fin (p ^ a * q)), R.readout () ⟨p, q, a⟩ π = U

private def fullProfile : Set ℕ := {k | 1 < k ∧ k < 2 ^ 2 * 3 ∧ k ∣ 2 ^ 2 * 3}

private theorem fullProfile_upset : ProperDivisorUpset (2 ^ 2 * 3) fullProfile := by
  constructor
  · intro k hk
    exact hk
  · intro a b ha hb hab
    exact hb

private theorem two_mem_fullProfile : 2 ∈ fullProfile := by
  change 1 < 2 ∧ 2 < 2 ^ 2 * 3 ∧ 2 ∣ 2 ^ 2 * 3
  decide

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨π, hπ⟩ := @law 2 3 2 (by decide) (by decide) (by decide) (by decide)
    fullProfile fullProfile_upset
  change (∅ : Set ℕ) = fullProfile at hπ
  exact Set.notMem_empty 2 (hπ.symm ▸ two_mem_fullProfile)

def sourceRegistration : Registration arena (type_of% @all_upsets_prime_pow_mul_prime) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@all_upsets_prime_pow_mul_prime, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    have hempty : ProperDivisorUpset (2 ^ 2 * 3) (∅ : Set ℕ) := by
      constructor
      · intro k hk
        exact (Set.notMem_empty k hk).elim
      · intro a b ha hb hab
        exact (Set.notMem_empty a ha).elim
    obtain ⟨π, hπ⟩ := @all_upsets_prime_pow_mul_prime 2 3 2
      (by decide) (by decide) (by decide) (by decide) ∅ hempty
    obtain ⟨σ, hσ⟩ := @all_upsets_prime_pow_mul_prime 2 3 2
      (by decide) (by decide) (by decide) (by decide) fullProfile fullProfile_upset
    refine ⟨⟨2, 3, 2⟩, π, σ, ?_⟩
    change RootProfile π ≠ RootProfile σ
    rw [hπ, hσ]
    intro h
    exact Set.notMem_empty 2 (h.symm ▸ two_mem_fullProfile)

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@all_upsets_prime_pow_mul_prime) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification.all_upsets_prime_pow_mul_prime.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification.sourceRegistration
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
    owner := `D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev scoreSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def scoreActual : Realization scoreSignature :=
  realize scoreSignature (fun _ params D => (params.1 ⌈/⌉ D) + (params.2 ⌈/⌉ D))
    (fun a => nomatch a)

private def scoreRejected : Realization scoreSignature :=
  realize scoreSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev scoreArena : Arena where
  signature := scoreSignature
  Law R := ∀ {x y tail D k : ℕ}, 0 < D → x + y + tail = D * k →
    (R.readout () ⟨x, y⟩ D ≤ k ↔ ∃ c : ℕ, y ≤ D * c ∧ D * c ≤ y + tail)

private theorem score_rejected_law : ¬ scoreArena.Law scoreRejected := by
  intro law
  obtain ⟨c, hlo, hhi⟩ := (@law 1 1 0 2 1 (by decide) (by decide)).mp (by decide)
  omega

def scoreSourceRegistration : Registration scoreArena (type_of% @two_block_score_iff_interval) where
  actual := scoreActual
  bridge := Iff.rfl
  variation := ⟨@two_block_score_iff_interval, scoreRejected, score_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    scoreArena.Law scoreActual scoreRejected score_rejected_law
  dependence := by
    intro _
    refine ⟨⟨2, 0⟩, 1, 2, ?_⟩
    change ((2 : ℕ) ⌈/⌉ 1) + ((0 : ℕ) ⌈/⌉ 1) ≠
      ((2 : ℕ) ⌈/⌉ 2) + ((0 : ℕ) ⌈/⌉ 2)
    decide

def scoreRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_block_score_iff_interval) (Realization scoreSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification.two_block_score_iff_interval.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification.scoreSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨scoreArena⟩
  objectArena := .source ⟨scoreArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scoreArena ⟨scoreSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature
    (fun _ params D => (params.1 ⌈/⌉ D) + (params.2 ⌈/⌉ D)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification
