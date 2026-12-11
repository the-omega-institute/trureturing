import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.LinearAlgebra.Matrix.SpectralIntegrality
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The source converse reads entries of a specified power of an integer matrix. -/

set_option autoImplicit false

namespace Reg.D5.S3.LinearAlgebra.Matrix.SpectralIntegrality

open _root_.D5.S3.LinearAlgebra.Matrix.SpectralIntegrality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

abbrev Params := Σ n : Type u, Σ _ : Fintype n, Σ _ : DecidableEq n,
    Σ _ : Matrix n n ℤ, Σ _ : ℕ, n

abbrev signature : Signature where
  Params := Params.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature.{u} :=
  realize signature
    (fun _ ⟨_n, _finite, _equality, A, m, x⟩ y => (A ^ m) x y)
    (fun e => nomatch e)

abbrev divisibilityArena : Arena where
  signature := signature.{u}
  Law R := ∀ {n : Type u} {K : Type v} [finite : Fintype n] [equality : DecidableEq n]
    [Field K] [CharZero K] [Nonempty n] [IsAlgClosed K]
    (A : Matrix n n ℤ) (p r m k : ℕ) [Fact p.Prime] (_ : m * (r - 1) < k)
    (_ : ∀ a ∈ spectrum K (A.map (Int.castRingHom K)), ∃ z : ℤ, a = (z : K))
    (_ : ∀ x y, (p : ℤ) ^ k ∣ R.readout () ⟨n, finite, equality, A, m, x⟩ y),
    ∀ a ∈ spectrum K (A.map (Int.castRingHom K)), ∃ z : ℤ, (p : ℤ) ^ r ∣ z ∧ a = (z : K)

theorem divisibility_bridge :
    type_of% (@spectrum_divisible_of_pow_entries.{u, v}) ↔
      divisibilityArena.{u, v}.Law actual.{u} := Iff.rfl

def constantZero : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem constantZeroFails : ¬ divisibilityArena.{u, v}.Law constantZero.{u} := by
  intro law
  let lift := (ULift.ringEquiv : ULift.{v} ℚ ≃+* ℚ).symm
  let : CharZero (ULift.{v} ℚ) :=
    charZero_of_injective_ringHom (f := lift.toRingHom) lift.injective
  let K := AlgebraicClosure (ULift.{v} ℚ)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A : Matrix PUnit.{u + 1} PUnit.{u + 1} ℤ := 1
  have cast_one : A.map (Int.castRingHom K) = 1 :=
    (Int.castRingHom K).mapMatrix.map_one
  have integral : ∀ a ∈ spectrum K (A.map (Int.castRingHom K)),
      ∃ z : ℤ, a = (z : K) := by
    rw [cast_one, spectrum.one_eq]
    intro a ha
    exact ⟨1, by simpa using ha⟩
  have mem : (1 : K) ∈ spectrum K (A.map (Int.castRingHom K)) := by
    rw [cast_one, spectrum.one_eq]
    exact Set.mem_singleton 1
  obtain ⟨z, hz, hcast⟩ := law (K := K) A 2 1 1 1 (by decide) integral
    (fun _ _ => dvd_zero _) 1 mem
  have hz' : (1 : ℤ) = z := Int.cast_injective (by simpa only [Int.cast_one] using hcast)
  subst z
  norm_num at hz

theorem divisibility_variation : Variation divisibilityArena.{u, v} actual.{u} :=
  ⟨divisibility_bridge.mp (@spectrum_divisible_of_pow_entries.{u, v}), constantZero,
    constantZeroFails⟩

theorem divisibility_sensitivity : Sensitivity divisibilityArena.{u, v} actual.{u} := by
  constructor
  · intro i
    exact ⟨constantZero, fun j different => (different (Subsingleton.elim j i)).elim,
      rfl, constantZeroFails⟩
  · intro i
    exact nomatch i

theorem entry_dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  let a : ULift.{u} (Fin 2) := ⟨0⟩
  let b : ULift.{u} (Fin 2) := ⟨1⟩
  refine ⟨⟨ULift.{u} (Fin 2), inferInstance, inferInstance, 1, 1, a⟩, a, b, ?_⟩
  change ((1 : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℤ) ^ 1) a a ≠
    ((1 : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℤ) ^ 1) a b
  simp [show a ≠ b by decide]

def divisibilityEvidence :
    Registration divisibilityArena.{u, v}
      (type_of% (@spectrum_divisible_of_pow_entries.{u, v})) where
  actual := actual
  bridge := divisibility_bridge
  variation := divisibility_variation
  sensitivity := divisibility_sensitivity
  dependence := entry_dependence

def divisibilityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, 0, 0, 0}
      (@spectrum_divisible_of_pow_entries.{u, v}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.LinearAlgebra.Matrix.SpectralIntegrality.divisibilityRegistration.unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.SpectralIntegrality.divisibilityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨divisibilityArena⟩
  objectArena := .source ⟨divisibilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source divisibilityArena ⟨divisibilityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨_n, _finite, _equality, A, m, x⟩ y => (A ^ m) x y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.SpectralIntegrality
    definition := none
    coordinates := #[0, 8, 11, 16]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "body", "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.LinearAlgebra.Matrix.SpectralIntegrality
