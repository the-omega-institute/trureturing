import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility

/-! The observed data are the entries in a row of the specified matrix power. -/

set_option autoImplicit false

namespace Reg.D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility

open _root_.D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι,
    Σ _ : Matrix ι ι ℤ, Σ _ : ℕ, ι

abbrev signature : Signature where
  Params := Params.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature
    (fun _ ⟨ι, _finite, _equality, A, r, x⟩ y => (A ^ (r * (Fintype.card ι - 1) + 1)) x y)
    (fun e => nomatch e)

abbrev divisibilityArena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [finite : Fintype ι] [equality : DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℤ) (p r : ℕ) [Fact p.Prime] (_ : 1 ≤ r)
    (_ : ∀ a ∈ spectrum ℂ (complexMatrix A), ∃ z : ℤ, a = (z : ℂ)),
    let n := Fintype.card ι
    let m := r * (n - 1) + 1
    let k := r * (m - n + 1)
    (∀ a ∈ spectrum ℂ (complexMatrix A), ∃ z : ℤ, (p : ℤ) ^ r ∣ z ∧ a = (z : ℂ)) ↔
      ∀ x y, (p : ℤ) ^ k ∣ R.readout () ⟨ι, finite, equality, A, r, x⟩ y

theorem divisibility_bridge :
    type_of% (@matrix_prime_power_iff.{u}) ↔ divisibilityArena.{u}.Law actual.{u} := Iff.rfl

def constantOne : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem constantOneFails : ¬ divisibilityArena.{u}.Law constantOne.{u} := by
  intro law
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have zeroMatrix : complexMatrix (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℤ) = 0 := by
    exact (Int.castRingHom ℂ).mapMatrix.map_zero
  have integral : ∀ a ∈ spectrum ℂ (complexMatrix (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℤ)),
      ∃ z : ℤ, a = (z : ℂ) := by
    rw [zeroMatrix]
    intro a ha
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at ha
    exact ⟨0, by simpa using ha⟩
  have divisible : ∀ a ∈ spectrum ℂ (complexMatrix (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℤ)),
      ∃ z : ℤ, (2 : ℤ) ^ 1 ∣ z ∧ a = (z : ℂ) := by
    intro a ha
    rw [zeroMatrix, spectrum.zero_eq, Set.mem_singleton_iff] at ha
    exact ⟨0, dvd_zero _, by simpa using ha⟩
  have impossible := (law (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℤ) 2 1 le_rfl integral).mp
    divisible PUnit.unit PUnit.unit
  change (2 : ℤ) ^ (1 * ((1 * (Fintype.card PUnit.{u + 1} - 1) + 1) -
    Fintype.card PUnit.{u + 1} + 1)) ∣ 1 at impossible
  simp at impossible

theorem divisibility_variation : Variation divisibilityArena.{u} actual.{u} :=
  ⟨divisibility_bridge.mp (@matrix_prime_power_iff.{u}), constantOne, constantOneFails⟩

theorem divisibility_sensitivity : Sensitivity divisibilityArena.{u} actual.{u} := by
  constructor
  · intro i
    exact ⟨constantOne, fun j different => (different (Subsingleton.elim j i)).elim,
      rfl, constantOneFails⟩
  · intro i
    exact nomatch i

theorem entry_dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  let a : ULift.{u} (Fin 2) := ⟨0⟩
  let b : ULift.{u} (Fin 2) := ⟨1⟩
  refine ⟨⟨ULift.{u} (Fin 2), inferInstance, inferInstance, 1, 1, a⟩, a, b, ?_⟩
  change ((1 : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℤ) ^ _) a a ≠
    ((1 : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℤ) ^ _) a b
  simp [show a ≠ b by decide]

def divisibilityEvidence :
    Registration divisibilityArena.{u} (type_of% (@matrix_prime_power_iff.{u})) where
  actual := realize signature
    (fun _ ⟨ι, _finite, _equality, A, r, x⟩ y => (A ^ (r * (Fintype.card ι - 1) + 1)) x y)
    (fun e => nomatch e)
  bridge := divisibility_bridge
  variation := divisibility_variation
  sensitivity := divisibility_sensitivity
  dependence := entry_dependence

def divisibilityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, 0, 0, 0}
      (@matrix_prime_power_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility.divisibilityRegistration.unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility.divisibilityEvidence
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
    (fun _ ⟨ι, _finite, _equality, A, r, x⟩ y => (A ^ (r * (Fintype.card ι - 1) + 1)) x y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility
    definition := none
    coordinates := #[0, 4, 6, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility
