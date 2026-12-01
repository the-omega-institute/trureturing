import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Factorization.ArithmeticalCongruence.Coordinates
import Reg.Support.SingleDependentReadout

/-! Source-bound escape registrations for singular arithmetical congruence coordinates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Factorization.ArithmeticalCongruence.Coordinates
open _root_.Reg.Support

namespace Reg.D5.S3.Factorization.ArithmeticalCongruence.Coordinates

open scoped BigOperators

namespace simultaneous_atom_grid

/-- The cardinality of the returned set of grid atoms. -/
abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => Finset ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ S => S.card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d c x L : ℕ), 1 < d → 1 < x → d ∣ x → x ≡ 1 [MOD c] → 0 < L →
    (∀ p ∈ x.primeFactors, p ^ L ≡ 1 [MOD c]) →
    ∃ D : ℕ, 0 < D ∧ ∀ n T : ℕ, 0 < T → D * T ^ x.primeFactors.card ≤ n →
      ∃ S : Finset ℕ, ∃ z : ℕ,
        R.readout () () S = T ^ (x.primeFactors.card - 1) ∧
        (∀ u ∈ S, (1 < u ∧ d ∣ u ∧ u ≡ 1 [MOD c]) ∧
          ¬ ∃ y w : ℕ, (1 < y ∧ d ∣ y ∧ y ≡ 1 [MOD c]) ∧
            (1 < w ∧ d ∣ w ∧ w ≡ 1 [MOD c]) ∧ y * w = u) ∧
        (1 < z ∧ d ∣ z ∧ z ≡ 1 [MOD c]) ∧ S.prod id * z = x ^ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨D, _, grid⟩ := h 2 1 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun _ _ => Nat.modEq_one)
  obtain ⟨_, _, hcard, _⟩ := grid D 1 (by decide) (by simp)
  change 0 = 1 ^ ((2 : ℕ).primeFactors.card - 1) at hcard
  simp at hcard

def family : Registration arena (type_of% @simultaneous_atom_grid) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@simultaneous_atom_grid, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨(), ∅, {1}, by decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@simultaneous_atom_grid) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Factorization.ArithmeticalCongruence.Coordinates.simultaneous_atom_grid
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Factorization.ArithmeticalCongruence.Coordinates.simultaneous_atom_grid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.ArithmeticalCongruence.Coordinates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end simultaneous_atom_grid

namespace support_power_bounds_of_grid

/-- The count at exponent n in the eventual lower estimate. -/
abbrev signature : Signature :=
  SingleDependentReadout.signature (ℕ → ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ K n => K n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (K : ℕ → ℕ) (r D C W : ℕ), 0 < r → 0 < D →
    (∀ n T : ℕ, 0 < T → D * T ^ r ≤ n → T ^ (r - 1) ≤ K n) →
    (∀ n T : ℕ, ∃ heavy : ℕ,
      K n ≤ C * (T + 1) ^ (r - 1) + heavy ∧ T * heavy ≤ n * W) →
    ∃ C₁ C₂ N : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < N ∧ ∀ n : ℕ, N ≤ n →
      n ^ (r - 1) ≤ C₁ * (R.readout () K n) ^ r ∧ (K n) ^ r ≤ C₂ * n ^ (r - 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have lower : ∀ n T : ℕ, 0 < T → 1 * T ^ (1 : ℕ) ≤ n → T ^ (1 - 1 : ℕ) ≤ 1 := by
    simp
  have upper : ∀ n T : ℕ, ∃ heavy : ℕ,
      1 ≤ 1 * (T + 1) ^ (1 - 1 : ℕ) + heavy ∧ T * heavy ≤ n * 0 := by
    intro n T
    exact ⟨0, by simp, by simp⟩
  obtain ⟨C₁, _, N, _, _, _, bound⟩ :=
    h (fun _ => 1) 1 1 1 0 (by decide) (by decide) lower upper
  have wrong := (bound N (Nat.le_refl N)).1
  change N ^ (1 - 1 : ℕ) ≤ C₁ * (0 : ℕ) ^ (1 : ℕ) at wrong
  simp at wrong

def family : Registration arena (type_of% @support_power_bounds_of_grid) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@support_power_bounds_of_grid, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨id, 0, 1, by decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@support_power_bounds_of_grid) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Factorization.ArithmeticalCongruence.Coordinates.support_power_bounds_of_grid
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Factorization.ArithmeticalCongruence.Coordinates.support_power_bounds_of_grid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ K n => K n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.ArithmeticalCongruence.Coordinates
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "body", "body", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end support_power_bounds_of_grid

end Reg.D5.S3.Factorization.ArithmeticalCongruence.Coordinates
