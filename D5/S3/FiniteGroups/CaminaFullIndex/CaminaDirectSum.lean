/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An element of order three commuting with an invertible one-plus-two block. -/
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaCandidate
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Tactic.FinCases

/-! An element of order three commuting with an invertible one-plus-two block. -/

set_option autoImplicit false

noncomputable section

namespace Camina.Counterexample

open scoped MatrixGroups
open Matrix

/-- The unit group of `𝔽₆₄` contains an element of order three. -/
private theorem exists_order_three_field64_unit : ∃ u : Field64ˣ, orderOf u = 3 := by
  let _ := Fintype.ofFinite Field64
  have hcard : Nat.card Field64ˣ = 63 := by
    rw [Nat.card_units, GaloisField.card 2 6 (by decide)]
    decide
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Field64ˣ)
  refine ⟨g ^ 21, ?_⟩
  rw [orderOf_pow' g (by decide), hg, hcard]
  decide

/-- A matrix in the `1 ⊕ 2` direct-sum shape. -/
def oneTwoBlock (a₀₀ a₁₁ a₁₂ a₂₁ a₂₂ : Field64) : Matrix (Fin 3) (Fin 3) Field64 :=
  !![a₀₀, 0, 0; 0, a₁₁, a₁₂; 0, a₂₁, a₂₂]

/-- The order-three scalar on the first direct summand. -/
private def oneTwoWitness (u : Field64ˣ) : Linear :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal (fun i : Fin 3 => if i = 0 then (u : Field64) else 1)) (by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp [Units.ne_zero u])

private theorem oneTwoWitness_matrix (u : Field64ˣ) :
    (oneTwoWitness u : Matrix (Fin 3) (Fin 3) Field64) =
      !![(u : Field64), 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oneTwoWitness]

private theorem oneTwoWitness_cube (u : Field64ˣ) (hu : orderOf u = 3) :
    oneTwoWitness u ^ 3 = Matrix.GeneralLinearGroup.scalar (Fin 3) (1 : Field64ˣ) := by
  apply Units.ext
  ext i j
  rw [pow_succ, pow_two]
  simp only [Matrix.GeneralLinearGroup.coe_mul]
  rw [oneTwoWitness_matrix]
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hup : (u : Field64) ^ 3 = 1 := by
    have h := pow_orderOf_eq_one u
    rw [hu] at h
    exact congrArg (fun z : Field64ˣ => (z : Field64)) h
  fin_cases i <;> fin_cases j
  all_goals first
    | (simp [mul_assoc]; done)
    | simpa [pow_three, mul_assoc] using hup

private theorem oneTwoWitness_nonscalar (u : Field64ˣ) (hu : orderOf u = 3) :
    ∀ v : Field64ˣ,
      Matrix.GeneralLinearGroup.scalar (Fin 3) v ≠ oneTwoWitness u := by
  intro v h
  have h00 := congrArg (fun m : Linear => (m : Matrix (Fin 3) (Fin 3) Field64) 0 0) h
  have h11 := congrArg (fun m : Linear => (m : Matrix (Fin 3) (Fin 3) Field64) 1 1) h
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, oneTwoWitness_matrix] at h00 h11
  have huv : (u : Field64) = 1 := by simpa using h00.symm.trans h11
  have : u = 1 := Units.ext huv
  subst u
  simp at hu

private theorem oneTwo_commutes (u : Field64ˣ)
    (a₀₀ a₁₁ a₁₂ a₂₁ a₂₂ : Field64)
    (ha : (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂).det ≠ 0) :
    oneTwoWitness u * Matrix.GeneralLinearGroup.mkOfDetNeZero
      (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂) ha =
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂) ha * oneTwoWitness u := by
  apply Units.ext
  ext i j
  change ((↑(oneTwoWitness u) : Matrix (Fin 3) (Fin 3) Field64) *
      oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂) i j =
    (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂ *
      (↑(oneTwoWitness u) : Matrix (Fin 3) (Fin 3) Field64)) i j
  rw [oneTwoWitness_matrix]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [oneTwoBlock, mul_comm]

/-- A `1 ⊕ 2` rational-canonical block gives a commuting projective element of order three.
The conclusion is divisibility of the projective centralizer. -/
theorem three_dvd_centralizer_of_one_two_block
    (a₀₀ a₁₁ a₁₂ a₂₁ a₂₂ : Field64)
    (ha : (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂).det ≠ 0) :
    3 ∣ Nat.card (Subgroup.centralizer
      ({(Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂) ha) : Projective)} : Set Projective)) := by
  obtain ⟨u, hu⟩ := exists_order_three_field64_unit
  let a : Linear := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (oneTwoBlock a₀₀ a₁₁ a₁₂ a₂₁ a₂₂) ha
  let y : Projective := Matrix.ProjGenLinGroup.mk (oneTwoWitness u)
  have hyord : orderOf y = 3 := by
    apply orderOf_pgl_mk_eq_prime (oneTwoWitness u) Nat.prime_three
    · exact ⟨1, (oneTwoWitness_cube u hu).symm⟩
    · exact oneTwoWitness_nonscalar u hu
  have hycomm : y ∈ Subgroup.centralizer ({Matrix.ProjGenLinGroup.mk a} : Set Projective) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← map_mul, ← map_mul]
    exact congrArg Matrix.ProjGenLinGroup.mk
      (oneTwo_commutes u a₀₀ a₁₁ a₁₂ a₂₁ a₂₂ ha)
  simpa [hyord] using
    (Subgroup.orderOf_dvd_natCard (Subgroup.centralizer
      ({Matrix.ProjGenLinGroup.mk a} : Set Projective)) hycomm)

theorem extension_projective_unit_card :
    (64 ^ 3 - 1) / (64 - 1) = 4161 ∧ 3 ∣ 4161 := by
  decide

end Camina.Counterexample
