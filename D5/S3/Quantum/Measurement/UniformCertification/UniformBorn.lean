/- GID: D5/S3/Quantum/Measurement/UniformCertification/UniformBorn
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/UniformBorn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Labelled Born probabilities for a common unitary at every qubit. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix ComplexOrder

noncomputable section

/-- The computational basis is indexed by labelled bitstrings. -/
abbrev Bits (n : ℕ) := Fin n → Fin 2

/-- The matrix of the common single-qubit operator in labelled computational coordinates. -/
def parallel (n : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  of fun b c => ∏ j, U (b j) (c j)

/-- The Born outcome law for Definition 1 of Mao–Wang–Gu–Li, arXiv:2508.09259v2. -/
def born {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (b : Fin n → Fin 2) : ℝ :=
  ((parallel n U * ρ * (parallel n U)ᴴ) b b).re

private lemma parallel_star (n : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (parallel n U)ᴴ = parallel n Uᴴ := by
  ext b c
  simp [parallel, ← starRingEnd_apply, map_prod]

private lemma parallel_mul (n : ℕ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    parallel n U * parallel n V = parallel n (U * V) := by
  ext b c
  simp only [parallel, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Fin 2)
    (fun i j => U (b i) j * V j (c i))).symm

/-- Parallel application of the identity leaves each labelled basis vector fixed. -/
theorem parallel_one (n : ℕ) : parallel n (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext b c
  simp only [parallel, Matrix.of_apply, Matrix.one_apply]
  by_cases h : b = c
  · subst c
    simp
  · obtain ⟨j, hj⟩ : ∃ j, b j ≠ c j := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- A uniform measurement uses a unitary on the full register. -/
theorem parallel_unitary (n : ℕ) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    parallel n U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  change parallel n U * (parallel n U)ᴴ = 1
  rw [parallel_star, parallel_mul]
  exact (congrArg (parallel n) hU).trans (parallel_one n)

/-- The state of a complex amplitude is its Hermitian outer product. -/
abbrev pureMatrix {B : Type*} (v : B → ℂ) : Matrix B B ℂ :=
  vecMulVec v (star v)

/-- The sum of squared moduli of a finite amplitude. -/
def mass {B : Type*} [Fintype B] (v : B → ℂ) : ℝ := ∑ b, Complex.normSq (v b)

lemma mass_eq_normSq {B : Type*} [Fintype B] (v : B → ℂ) :
    (mass v : ℂ) = star v ⬝ᵥ v := by
  simp [mass, dotProduct, Complex.normSq_eq_conj_mul_self, Pi.star_apply]

/-- The squared fidelity to a pure target, as a trace. -/
def fidelity {B : Type*} [Fintype B] (v : B → ℂ) (ρ : Matrix B B ℂ) : ℝ :=
  (trace (pureMatrix v * ρ)).re

/-- Born probabilities of a pure amplitude are squared moduli of transformed coordinates. -/
theorem born_pure {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : (Fin n → Fin 2) → ℂ) (b : Fin n → Fin 2) :
    born U (pureMatrix v) b = Complex.normSq ((parallel n U *ᵥ v) b) := by
  unfold born
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  rw [mul_comm]
  change (star _ * _ : ℂ).re = _
  rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

end

end D5.S3.Quantum.Measurement.UniformCertification
