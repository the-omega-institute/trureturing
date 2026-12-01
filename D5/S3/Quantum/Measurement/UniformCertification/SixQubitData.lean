/- GID: D5/S3/Quantum/Measurement/UniformCertification/SixQubitData
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/SixQubitData
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational singlet amplitudes and the positive mixed matrix for a six-qubit measurement separation. -/

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix
open scoped ComplexOrder

/-- The computational basis is indexed by labelled bitstrings. -/
abbrev Bits (n : ℕ) := Fin n → Fin 2

private def matchingOrder : Fin 5 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 2, 5, 3, 4], ![0, 3, 1, 2, 4, 5],
    ![0, 5, 1, 2, 3, 4], ![0, 5, 1, 4, 2, 3]]

/-- The ordered pairs of sites in each of the five singlet products. -/
def matching (m : Fin 5) (p : Fin 3) (s : Fin 2) : Fin 6 :=
  matchingOrder m ⟨2 * p.val + s.val, by omega⟩

/-- The rational matrix whose columns are products of three unnormalized singlets. -/
def singletColumns : Matrix (Bits 6) (Fin 5) ℚ :=
  of fun b m =>
    ∏ p : Fin 3, ((b (matching m p 0)).val - (b (matching m p 1)).val : ℚ)

/-- The coefficients of the target amplitude in the singlet columns. -/
def targetCoefficients : Fin 5 → ℚ := ![3, -4, -3, -8, -5]

/-- The mixed state's coefficient matrix in the same columns. -/
def mixedCoefficients : Matrix (Fin 5) (Fin 5) ℚ :=
  !![15, -9, -6, -19, -12;
     -9, 16, 8, 27, 16;
     -6, 8, 9, 19, 14;
     -19, 27, 19, 54, 35;
     -12, 16, 14, 35, 25]

private def lower : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     -3 / 5, 1, 0, 0, 0;
     -2 / 5, 22 / 53, 1, 0, 0;
     -19 / 15, 78 / 53, 261 / 253, 1, 0;
     -4 / 5, 44 / 53, 294 / 253, 855 / 1438, 1]

private def pivots : Fin 5 → ℚ := ![15, 53 / 5, 253 / 53, 1438 / 759, 1407 / 1438]

private theorem factorization :
    lower * diagonal pivots * lowerᵀ = mixedCoefficients := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The target's unnormalized amplitude. -/
def targetNumerator : Bits 6 → ℚ := singletColumns *ᵥ targetCoefficients

/-- The target numerator as a rank-one matrix. -/
def pureNumerator : Matrix (Bits 6) (Bits 6) ℚ :=
  vecMulVec targetNumerator targetNumerator

/-- The mixed numerator before the common normalization. -/
def mixedNumerator : Matrix (Bits 6) (Bits 6) ℚ :=
  singletColumns * mixedCoefficients * singletColumnsᵀ

/-- The normalized pure witness. -/
def pureState : Matrix (Bits 6) (Bits 6) ℚ := (596 : ℚ)⁻¹ • pureNumerator

/-- The normalized mixed witness. -/
def mixedState : Matrix (Bits 6) (Bits 6) ℚ := (596 : ℚ)⁻¹ • mixedNumerator

set_option maxRecDepth 100000 in
theorem target_norm : trace pureNumerator = 596 := by
  simp only [pureNumerator, trace, diag, vecMulVec]
  decide +kernel

set_option maxRecDepth 100000 in
theorem matching_diagonal : ∀ b : Bits 6, mixedNumerator b b = pureNumerator b b := by
  simp only [mixedNumerator, pureNumerator, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, singletColumns, targetNumerator, Matrix.mulVec, dotProduct, of_apply]
  decide +kernel

set_option maxRecDepth 100000 in
theorem mixed_trace : trace mixedNumerator = 596 := by
  calc
    _ = trace pureNumerator := Finset.sum_congr rfl fun b _ => matching_diagonal b
    _ = _ := target_norm

private noncomputable abbrev castRat := algebraMap ℚ ℂ

/-- Complex embedding of the rational singlet columns. -/
noncomputable def columns : Matrix (Bits 6) (Fin 5) ℂ := singletColumns.map castRat

private lemma cast_transpose {ι κ : Type*} (A : Matrix ι κ ℚ) :
    Aᵀ.map castRat = (A.map castRat)ᴴ := by
  ext i j
  change ((A j i : ℚ) : ℂ) = star ((A j i : ℚ) : ℂ)
  rw [star_ratCast]

private lemma cast_diagonal :
    (diagonal pivots).map castRat = diagonal (fun i => castRat (pivots i)) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

private lemma coefficients_psd : (mixedCoefficients.map castRat).PosSemidef := by
  rw [← factorization]
  simp only [Matrix.map_mul, cast_transpose, cast_diagonal]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [pivots, Complex.nonneg_iff]

/-- The matrix with the given mixed rational entries is positive semidefinite over ℂ. -/
theorem mixed_positive : (mixedState.map castRat).PosSemidef := by
  have h := coefficients_psd.mul_mul_conjTranspose_same columns
  have hnum : (mixedNumerator.map castRat).PosSemidef := by
    simpa only [mixedNumerator, Matrix.map_mul, cast_transpose, columns] using h
  have hs : 0 ≤ (596 : ℂ)⁻¹ := by norm_num [Complex.nonneg_iff]
  have he : mixedState.map castRat = (596 : ℂ)⁻¹ • mixedNumerator.map castRat := by
    ext i j
    simp [mixedState]
  rw [he]
  exact hnum.smul hs

set_option maxRecDepth 100000 in
theorem gram_fidelity_numerator :
    trace (pureNumerator * mixedNumerator) = 316768 := by
  simp only [pureNumerator, mixedNumerator, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec, trace, diag]
  decide +kernel

theorem exact_fidelity :
    trace (pureState * mixedState) = (19798 : ℚ) / 22201 := by
  simp [pureState, mixedState, trace_smul]
  rw [gram_fidelity_numerator]
  norm_num

theorem exact_infidelity :
    1 - trace (pureState * mixedState) = (2403 : ℚ) / 22201 := by
  rw [exact_fidelity]
  norm_num

end D5.S3.Quantum.Measurement.UniformCertification
