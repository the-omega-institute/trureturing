/- GID: D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.claim; result=D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.result; claim=D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.claim
   digest: The entrywise modulus of a positive Gram matrix on four labels need not be positive. -/

import D5.S3.Quantum.Information.GramGeometry.FourStateCycleGram

/-! A real rank-two positive Gram matrix on four labels with an indefinite entrywise modulus. -/

open Matrix Unitary
open scoped ComplexOrder ComplexConjugate MatrixOrder Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.FourLabels

open D5.S3.Quantum.Information.GramGeometry.FourStateCycleGram (cycleGram equal_modulus_iff)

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
  · intro h
    let a : ℝ := Real.sqrt 2 / 2
    let paired : Fin 4 → Fin 4 := ![0, 2, 1, 3]
    have nonneg : 0 ≤ a := by dsimp [a]; positivity
    have permuted : ((fourLabelGram.map fun z => (‖z‖ : ℂ)).submatrix paired paired) =
        cycleGram a a a a 1 := by
      rw [four_label_gram_entries]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cycleGram, paired, a, Matrix.submatrix_apply, Matrix.map_apply, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hcycle : (cycleGram a a a a 1).PosSemidef := permuted ▸ h.submatrix paired
    have bound := (equal_modulus_iff (r := a) (z := 1) (by simp)).mp hcycle
    have square : a ^ 2 = 1 / 2 := by
      dsimp [a]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [square] at bound
    norm_num [show (1 : ℂ) + 1 = 2 by norm_num, Complex.norm_ofNat] at bound
  · intro h
    have h0 := congrFun h 0
    norm_num [v] at h0

/-- Entrywise modulus would preserve positivity on every four-label Gram matrix. -/
def claim : Prop := ∀ A : Matrix (Fin 4) (Fin 4) ℂ, A.PosSemidef →
  (A.map fun z => (‖z‖ : ℂ)).PosSemidef

/-- The four equally spaced directions give a counterexample to the proposed extension. -/
theorem result : ¬ claim := by
  intro preserves
  exact four_label_obstruction.2.1 (preserves _ four_label_obstruction.1)

end D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.FourLabels
