/- GID: D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [gid:D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum]
   utility: none
   digest: The entrywise modulus of a positive Gram matrix on four labels need not be positive. -/

import D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum

/-! A real rank-two positive Gram matrix on four labels with an indefinite entrywise modulus. -/

open Matrix Unitary
open scoped ComplexOrder ComplexConjugate MatrixOrder Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.FourLabels

open Optimum

def fourLabelVectors : Matrix (Fin 4) (Fin 2) ℂ :=
  let a := (Real.sqrt 2 / 2 : ℝ)
  !![1, 0; (a : ℂ), a; 0, 1; -(a : ℂ), a]

def fourLabelGram : Matrix (Fin 4) (Fin 4) ℂ :=
  fourLabelVectors * fourLabelVectorsᴴ

private theorem four_label_gram_entries :
    fourLabelGram =
      let a := (Real.sqrt 2 / 2 : ℝ)
      !![1, (a : ℂ), 0, -a; a, 1, a, 0; 0, a, 1, a; -a, 0, a, 1] := by
  have ha : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourLabelGram, fourLabelVectors, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.conj_ofReal, map_ofNat] <;>
    linear_combination (1 / 2 : ℂ) * ha

private theorem four_label_abs_eigenvector :
    (fourLabelGram.map fun z => (‖z‖ : ℂ)) *ᵥ (![1, -1, 1, -1] : Fin 4 → ℂ) =
      (1 - Real.sqrt 2) • (![1, -1, 1, -1] : Fin 4 → ℂ) := by
  rw [four_label_gram_entries]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.map_apply,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_div] <;> ring

theorem four_label_obstruction : fourLabelGram.PosSemidef ∧
    ¬ (fourLabelGram.map fun z => (‖z‖ : ℂ)).PosSemidef ∧
    ∃ v : Fin 4 → ℂ, v ≠ 0 ∧
      (fourLabelGram.map fun z => (‖z‖ : ℂ)) *ᵥ v = (1 - Real.sqrt 2) • v := by
  let v : Fin 4 → ℂ := ![1, -1, 1, -1]
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _, ?_, v, ?_,
    four_label_abs_eigenvector⟩
  · intro ha
    have hv := (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg v)).1
    rw [four_label_abs_eigenvector] at hv
    have growth : 1 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    change 0 ≤ (star v ⬝ᵥ ((1 - Real.sqrt 2) • v)).re at hv
    simp [v, dotProduct, Fin.sum_univ_succ, Pi.star_apply, Complex.real_smul, Complex.ofReal_sub,
      Complex.add_re] at hv
    linarith
  · intro h
    have h0 := congrFun h 0
    norm_num [v] at h0

end D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.FourLabels
