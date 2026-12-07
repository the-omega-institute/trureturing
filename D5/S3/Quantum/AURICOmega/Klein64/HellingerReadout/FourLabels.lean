/- GID: D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.claim; result=D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.result; claim=D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.claim
   digest: On four labels the phase-free spectral formula can predict positive squared Hellinger distance to an exactly realizable table. -/

import D5.S3.Quantum.Information.GramGeometry.FourStateCycleGram
import D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum

/-! A real rank-two positive Gram matrix on four labels with an indefinite entrywise modulus. -/

open Matrix Unitary
open scoped ComplexOrder ComplexConjugate MatrixOrder Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.FourLabels

attribute [local instance 102] instDecidableEqFin

open RHLinalg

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

open D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum

private theorem norm_matrixPos_lt {A : Matrix (Fin 4) (Fin 4) ℂ} (h : A.IsHermitian)
    (indefinite : ¬ A.PosSemidef) : ‖hermPosPart h‖ < ‖A‖ := by
  let P := hermPosPart h
  let N := hermNegPart h
  have difference : P - N = A := hermPosPart_sub_hermNegPart h
  have negative : N ≠ 0 := by
    intro zero
    rw [zero, sub_zero] at difference
    exact indefinite (difference ▸ hermPosPart_posSemidef h)
  have orthogonal : N * P = 0 := hermNegPart_mul_hermPosPart h
  have squares : ‖A‖ ^ 2 = ‖P‖ ^ 2 + ‖N‖ ^ 2 := by
    rw [← norm_diagonal_sum A h, ← norm_diagonal_sum P (hermPosPart_posSemidef h).isHermitian,
      ← norm_diagonal_sum N (hermNegPart_posSemidef h).isHermitian]
    have cross : (P * N).trace = 0 := by rw [Matrix.trace_mul_comm, orthogonal, Matrix.trace_zero]
    conv_lhs => rw [← difference]
    simp [tracePair, sub_mul, mul_sub, orthogonal, cross]
  have positive := norm_pos_iff.mpr negative
  by_contra! reverse
  have product := mul_nonneg (sub_nonneg.mpr reverse)
    (add_nonneg (norm_nonneg P) (norm_nonneg A))
  nlinarith [sq_pos_of_pos positive]

/-- The zero-phase spectral value would lower-bound the distance to every physical readout. -/
def claim : Prop := ∀ p : Matrix (Fin 4) (Fin 4) ℝ,
  (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j = 1) →
  ∀ (h : ((symmetricRoots p).map Complex.ofReal).IsHermitian) (R : Matrix (Fin 4) (Fin 4) ℂ),
    Density R → 1 - ‖hermPosPart h‖ ≤ hellingerSq p (physicalReadout R)

/-- The signed four-label Gram readout is exact and its zero-phase spectral value is positive. -/
theorem result : ¬ claim := by
  intro lowerBound
  obtain ⟨gramPositive, absIndefinite, _⟩ := four_label_obstruction
  have gramNonzero : fourLabelGram ≠ 0 := by
    intro zero
    have entry := congrFun (congrFun zero 0) 0
    norm_num [four_label_gram_entries] at entry
  have scalePositive : 0 < ‖fourLabelGram‖ := norm_pos_iff.mpr gramNonzero
  let Y : Matrix (Fin 4) (Fin 4) ℂ := ‖fourLabelGram‖⁻¹ • fourLabelGram
  have hy : Y ∈ psdSphere := by
    refine ⟨gramPositive.smul (by positivity), ?_⟩
    dsimp [Y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ scalePositive.ne']
  let p := physicalReadout Y
  have entries (i j : Fin 4) : p i j = ‖Y i j‖ ^ 2 := by
    change ‖Y i j‖ ^ 2 / tracePair Y Y = _
    rw [norm_diagonal_sum Y hy.1.isHermitian, hy.2, one_pow, div_one]
  have nonneg (i j : Fin 4) : 0 ≤ p i j := by rw [entries]; positivity
  have total : ∑ i, ∑ j, p i j = 1 := by
    simp_rw [entries]
    rw [← frobenius_sq, hy.2, one_pow]
  let A := (symmetricRoots p).map Complex.ofReal
  have modulus : A = Y.map (fun z => (‖z‖ : ℂ)) := by
    ext i j
    have conjugate := congrFun (congrFun hy.1.isHermitian.eq i) j
    have normSym : ‖Y j i‖ = ‖Y i j‖ := by
      simpa [Matrix.conjTranspose_apply, Complex.norm_conj] using congrArg norm conjugate
    simp [A, symmetricRoots, entries, Real.sqrt_sq (norm_nonneg _), normSym]
  have h : A.IsHermitian := by
    rw [modulus]
    exact hy.1.isHermitian.map _ (fun z => by simp)
  have absScale : ‖fourLabelGram‖ • A = fourLabelGram.map (fun z => (‖z‖ : ℂ)) := by
    ext i j
    change (‖fourLabelGram‖ : ℝ) • A i j = _
    rw [modulus]
    simp only [Matrix.map_apply, Y, Matrix.smul_apply, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr scalePositive.le), ← Complex.ofReal_mul]
    rw [← mul_assoc, mul_inv_cancel₀ scalePositive.ne', one_mul]
  have indefinite : ¬ A.PosSemidef := fun hp => absIndefinite (absScale ▸ hp.smul scalePositive.le)
  have normA : ‖A‖ = 1 := by
    have square : ‖A‖ ^ 2 = 1 := by
      rw [modulus, frobenius_sq]
      simp only [Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      rw [← frobenius_sq, hy.2, one_pow]
    nlinarith [norm_nonneg A]
  obtain ⟨R, density, readout⟩ := psd_to_density Y hy
  have exactDistance : hellingerSq p (physicalReadout R) = 0 := by
    rw [readout]
    dsimp only [hellingerSq]
    simp_rw [show physicalReadout Y = p from rfl, ← sq, Real.sqrt_sq (nonneg _ _), total, sub_self]
  have positiveValue := norm_matrixPos_lt h indefinite
  rw [normA] at positiveValue
  have estimate := lowerBound p nonneg total h R density
  change 1 - ‖hermPosPart h‖ ≤ hellingerSq p (physicalReadout R) at estimate
  rw [exactDistance] at estimate
  linarith

end D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.FourLabels
