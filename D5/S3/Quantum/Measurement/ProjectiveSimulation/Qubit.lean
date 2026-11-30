/- GID: D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ProjectiveSimulation/Qubit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact stochastic readout and response of independently mixed qubit PVMs. -/

import D5.S3.Quantum.Measurement.Bloch.QubitBloch
import D5.S3.Quantum.Foundation.FiniteStateChannel
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Sharp qubit branches, local classical readout and the joint Born probability. -/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker InnerProductSpace
open D5.S3.Quantum.Measurement.FourQubitParentConstruction (B B_formula_core scalarB)
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)

namespace D5.S3.Quantum.Measurement.ProjectiveSimulation

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
abbrev Bloch := EuclideanSpace ℝ (Fin 3)
abbrev QubitPair := Fin 2 × Fin 2

/-- The two outcomes of a sharp qubit measurement along an antipodal axis. -/
def projector (m : Bloch) (b : Bool) : Qubit :=
  (1 / 2 : ℂ) • scalarB 1 (if b then m else -m)

private theorem bloch_zero : B (0 : Bloch) = 0 := by
  simp [B]

private theorem bloch_neg (m : Bloch) : B (-m) = -B m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B_formula_core] <;> ring

private theorem bloch_hermitian (m : Bloch) : (B m).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [B_formula_core] <;> ring

private theorem bloch_sq (m : Bloch) : B m * B m = (‖m‖ ^ 2 : ℝ) • (1 : Qubit) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [B_formula_core, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- The branch formula gives complementary Hermitian idempotents. -/
theorem projector_pair (m : Bloch) (hm : ‖m‖ = 1) :
    (∀ b, (projector m b).IsHermitian ∧ projector m b * projector m b = projector m b) ∧
      projector m false + projector m true = 1 := by
  have hsq : B m * B m = 1 := by rw [bloch_sq, hm]; simp
  have formTrue : projector m true = (1 / 2 : ℂ) • (1 + B m) := by simp [projector, scalarB]
  have formFalse : projector m false = (1 / 2 : ℂ) • (1 - B m) := by
    simp [projector, scalarB, bloch_neg, sub_eq_add_neg]
  constructor
  · intro b
    cases b
    · rw [formFalse]
      refine ⟨(Matrix.isHermitian_one.sub (bloch_hermitian m)).smul
        (by norm_num : star (1 / 2 : ℂ) = 1 / 2), ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, one_mul,
        one_mul, mul_one, hsq]
      module
    · rw [formTrue]
      refine ⟨(Matrix.isHermitian_one.add (bloch_hermitian m)).smul
        (by norm_num : star (1 / 2 : ℂ) = 1 / 2), ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, one_mul,
        one_mul, mul_one, hsq]
      module
  · rw [formFalse, formTrue]
    module

variable {Ω : Type*} [Fintype Ω]

/-- A finite local mixture of sharp qubit measurements and stochastic outcome maps.
The trivial qubit PVM is represented by using the same output law for both outcomes. -/
def Simulable (A : Ω → Qubit) : Prop :=
  ∃ (r : ℕ) (w : Fin r → ℝ) (m : Fin r → Bloch) (p : Fin r → Bool → Ω → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖m j‖ = 1) ∧
    (∀ j b s, 0 ≤ p j b s) ∧ (∀ j b, ∑ s, p j b s = 1) ∧
    ∀ s, A s = ∑ j, ∑ b, (w j * p j b s : ℝ) • projector (m j) b

/-- Born probability of local effects on the given joint density state. -/
def joint (ρ : DensityState QubitPair) (A C : Qubit) : ℝ :=
  (Matrix.trace (CStarMatrix.ofMatrix.symm ρ.val * (A ⊗ₖ C))).re

/-- Two independently mixed local measurements of one joint density state. -/
def Realizable (P : Ω → Ω → ℝ) : Prop :=
  ∃ (ρ : DensityState QubitPair) (A C : Ω → Qubit),
    Simulable A ∧ Simulable C ∧ ∀ s t, joint ρ (A s) (C t) = P s t

end D5.S3.Quantum.Measurement.ProjectiveSimulation
