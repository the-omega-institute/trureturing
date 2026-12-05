/- GID: D5/S3/Quantum/Measurement/FlatBasisDephasingDiscrimination
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/FlatBasisDephasingDiscrimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One-copy discrimination of equally likely basis states mixed with uniform noise. -/

import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.FlatBasisDephasingDiscrimination

noncomputable section

variable {d : ℕ}

/-- Eigenvalues of the noisy state whose input label was `a`. -/
def noisySpectrum (η : ℝ) (a j : Fin d) : ℝ :=
  (if j = a then 1 - η else 0) + η / d

/-- Uniform-prior success for a measurement with entries
`M a j = Pr(guess a | basis index j)`. -/
def success (η : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ a, ∑ j, M a j * noisySpectrum η a j) / d

private theorem success_formula (hd : 0 < d) (η : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M ∈ Matrix.colStochastic ℝ (Fin d)) :
    success η M = (1 - η) * ((∑ a, M a a) / d) + η / d := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hs (a : Fin d) :
      (∑ j, M a j * noisySpectrum η a j) =
        M a a * (1 - η) + ∑ j, M a j * (η / d) := by
    simp [noisySpectrum, mul_add, Finset.sum_add_distrib, mul_ite]
  have hnoise : (∑ a : Fin d, ∑ j : Fin d, M a j * (η / d)) = η := by
    calc
      (∑ a : Fin d, ∑ j : Fin d, M a j * (η / d)) =
          ∑ j : Fin d, ∑ a : Fin d, M a j * (η / d) := Finset.sum_comm
      _ = ∑ _ : Fin d, η / d := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_mul, Matrix.sum_col_of_mem_colStochastic hM j, one_mul]
      _ = η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hdR]
  unfold success
  simp_rw [hs, Finset.sum_add_distrib, hnoise]
  rw [← Finset.sum_mul]
  ring

private theorem one_colStochastic (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℝ) ∈ Matrix.colStochastic ℝ (Fin d) :=
  (Matrix.colStochastic ℝ (Fin d)).one_mem

/-- Every stochastic measurement of the commuting states obeys the bound.
The identity measurement attains it by reporting its basis outcome. -/
theorem optimal_success (hd : 0 < d) (η : ℝ) (hη : η ≤ 1) :
    (∀ M ∈ Matrix.colStochastic ℝ (Fin d), success η M ≤ 1 - η + η / d) ∧
    (1 : Matrix (Fin d) (Fin d) ℝ) ∈ Matrix.colStochastic ℝ (Fin d) ∧
    success η (1 : Matrix (Fin d) (Fin d) ℝ) = 1 - η + η / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨?_, one_colStochastic d, ?_⟩
  · intro M hM
    have hentry (a : Fin d) : M a a ≤ 1 := Matrix.le_one_of_mem_colStochastic hM
    have hsum : (∑ a, M a a) ≤ (d : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hentry a)
    have havg : (∑ a, M a a) / (d : ℝ) ≤ 1 :=
      (div_le_iff₀ hdR).mpr (by simpa using hsum)
    rw [success_formula hd η M hM]
    have hmul := mul_le_mul_of_nonneg_left havg (sub_nonneg.mpr hη)
    simpa only [mul_one] using add_le_add hmul (le_refl (η / (d : ℝ)))
  · rw [success_formula hd η _ (one_colStochastic d)]
    simp [ne_of_gt hdR]

/-- The diagonal of a POVM in the common eigenbasis is its stochastic measurement. -/
def measurementArray
    (E : Fin d → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℝ :=
  fun a j => (E a j j).re

private theorem measurementArray_colStochastic
    (E : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hPos : ∀ a, (E a).PosSemidef) (hID : ∑ a, E a = 1) :
    measurementArray E ∈ Matrix.colStochastic ℝ (Fin d) := by
  refine Matrix.mem_colStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro a j
    exact (Complex.nonneg_iff.mp ((hPos a).diag_nonneg (i := j))).1
  · intro j
    have h := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => (X j j).re) hID
    simpa [measurementArray, Matrix.sum_apply, Matrix.one_apply, Complex.re_sum] using h

/-- The actual Born-rule average in the common eigenbasis. -/
def bornSuccess (η : ℝ) (E : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (∑ a, (Matrix.trace (E a * Matrix.diagonal
    (fun j => (noisySpectrum η a j : ℂ)))).re) / d

private theorem bornSuccess_eq_success (η : ℝ) (E : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    bornSuccess η E = success η (measurementArray E) := by
  simp [bornSuccess, success, measurementArray, Matrix.trace, Matrix.mul_diagonal,
    Complex.re_sum, Complex.mul_re]

/-- The projective measurement that identifies every eigenbasis vector. -/
def basisMeasurement (a : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => if j = a then 1 else 0

private theorem basisMeasurement_pos (a : Fin d) : (basisMeasurement a).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro j
  by_cases h : j = a <;> simp [h]

private theorem basisMeasurement_sum (d : ℕ) :
    (∑ a : Fin d, basisMeasurement a) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [basisMeasurement, Matrix.sum_apply]
  · simp [basisMeasurement, Matrix.sum_apply, h]

/-- Arbitrary complex POVMs satisfy the optimal success bound, with equality
for the projective measurement in the common eigenbasis. -/
theorem optimal_born_success (hd : 0 < d) (η : ℝ) (hη : η ≤ 1) :
    (∀ E : Fin d → Matrix (Fin d) (Fin d) ℂ,
      (∀ a, (E a).PosSemidef) → (∑ a, E a = 1) →
        bornSuccess η E ≤ 1 - η + η / d) ∧
    (∀ a : Fin d, (basisMeasurement a).PosSemidef) ∧
    (∑ a : Fin d, basisMeasurement a) = 1 ∧
    bornSuccess η (basisMeasurement (d := d)) = 1 - η + η / d := by
  obtain ⟨hbound, _, heq⟩ := optimal_success hd η hη
  refine ⟨?_, basisMeasurement_pos, basisMeasurement_sum d, ?_⟩
  · intro E hPos hID
    rw [bornSuccess_eq_success]
    exact hbound _ (measurementArray_colStochastic E hPos hID)
  · rw [bornSuccess_eq_success]
    have hArray : measurementArray (basisMeasurement (d := d)) = 1 := by
      ext a j
      by_cases h : a = j
      · subst j
        simp [measurementArray, basisMeasurement]
      · simp [measurementArray, basisMeasurement, h, Ne.symm h]
    rw [hArray, heq]


/-- The rank-one projector for column `a` of the signal basis `U`, expressed
in computational coordinates. -/
def basisProjector (U : Matrix (Fin d) (Fin d) ℂ) (a : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  U * basisMeasurement a * Uᴴ

/-- Interpolate the identity channel and computational-basis dephasing. -/
def dephase (η : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • Matrix.diagonal (fun j => ρ j j)

private theorem basisProjector_apply (U : Matrix (Fin d) (Fin d) ℂ) (a i j : Fin d) :
    basisProjector U a i j = U i a * star (U j a) := by
  rw [basisProjector, Matrix.mul_apply]
  simp only [basisMeasurement, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp [mul_ite, ite_mul]

private theorem spectrum_split (η : ℝ) (a : Fin d) :
    Matrix.diagonal (fun j => (noisySpectrum η a j : ℂ)) =
      ((1 - η : ℝ) : ℂ) • basisMeasurement a +
        ((η / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hia : i = a <;>
      simp [noisySpectrum, basisMeasurement, smul_eq_mul, hia]
  · simp [basisMeasurement, smul_eq_mul, hij]

private theorem pinch_basisProjector (U : Matrix (Fin d) (Fin d) ℂ)
    (hFlat : ∀ i a, U i a * star (U i a) = ((d : ℝ)⁻¹ : ℂ)) (a : Fin d) :
    Matrix.diagonal (fun j => basisProjector U a j j) =
      ((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simpa [basisProjector_apply, smul_eq_mul] using hFlat i a
  · simp [smul_eq_mul, h]

private theorem dephase_basisProjector (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U * Uᴴ = 1) (hFlat : ∀ i a, U i a * star (U i a) = ((d : ℝ)⁻¹ : ℂ))
    (η : ℝ) (a : Fin d) :
    dephase η (basisProjector U a) =
      U * Matrix.diagonal (fun j => (noisySpectrum η a j : ℂ)) * Uᴴ := by
  rw [dephase, pinch_basisProjector U hFlat, spectrum_split]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, basisProjector, hU, smul_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]

/-- One-copy Born-rule success after fixed computational-basis dephasing,
with input projectors the columns of `U` and equal priors. -/
def dephasedSuccess (U : Matrix (Fin d) (Fin d) ℂ) (η : ℝ)
    (E : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (∑ a, (Matrix.trace (E a * dephase η (basisProjector U a))).re) / d

private theorem dephasedSuccess_eq_bornSuccess (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U * Uᴴ = 1) (hFlat : ∀ i a, U i a * star (U i a) = ((d : ℝ)⁻¹ : ℂ))
    (η : ℝ) (E : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    dephasedSuccess U η E = bornSuccess η (fun a => Uᴴ * E a * U) := by
  have hTrace (a : Fin d) :
      Matrix.trace (E a * dephase η (basisProjector U a)) =
        Matrix.trace ((Uᴴ * E a * U) *
          Matrix.diagonal (fun j => (noisySpectrum η a j : ℂ))) := by
    rw [dephase_basisProjector U hU hFlat]
    let T := Matrix.diagonal (fun j => (noisySpectrum η a j : ℂ))
    change Matrix.trace (E a * (U * T * Uᴴ)) = Matrix.trace ((Uᴴ * E a * U) * T)
    calc
      Matrix.trace (E a * (U * T * Uᴴ)) =
          Matrix.trace ((E a * U * T) * Uᴴ) := by simp only [mul_assoc]
      _ = Matrix.trace (Uᴴ * (E a * U * T)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Uᴴ * E a * U) * T) := by simp only [mul_assoc]
  unfold dephasedSuccess bornSuccess
  simp_rw [hTrace]

/-- For any flat unitary signal basis, computational-basis dephasing has
one-copy minimum-error success `1 - η + η / d`. The signal basis measurement
attains the bound among all POVMs. -/
theorem optimal_dephasing_success (hd : 0 < d) (η : ℝ) (hη : η ∈ Set.Icc 0 1)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (hFlat : ∀ i a, U i a * star (U i a) = ((d : ℝ)⁻¹ : ℂ)) :
    (∀ E : Fin d → Matrix (Fin d) (Fin d) ℂ,
      (∀ a, (E a).PosSemidef) → (∑ a, E a = 1) →
        dephasedSuccess U η E ≤ 1 - η + η / d) ∧
    (∀ a : Fin d, (basisProjector U a).PosSemidef) ∧
    (∑ a : Fin d, basisProjector U a) = 1 ∧
    dephasedSuccess U η (basisProjector U) = 1 - η + η / d := by
  obtain ⟨hbound, hpos, hsum, heq⟩ := optimal_born_success hd η hη.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hE hEid
    rw [dephasedSuccess_eq_bornSuccess U hU hFlat]
    apply hbound
    · intro a
      have hp := (hE a).conjTranspose_mul_mul_same U
      simpa only [mul_assoc] using hp
    · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hEid, Matrix.mul_one, hU']
  · intro a
    exact (hpos a).mul_mul_conjTranspose_same U
  · simp only [basisProjector]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one, hU]
  · rw [dephasedSuccess_eq_bornSuccess U hU hFlat]
    have hEffect : (fun a => Uᴴ * basisProjector U a * U) = basisMeasurement := by
      funext a
      unfold basisProjector
      calc
        Uᴴ * (U * basisMeasurement a * Uᴴ) * U =
            (Uᴴ * U) * basisMeasurement a * (Uᴴ * U) := by simp only [mul_assoc]
        _ = basisMeasurement a := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    rw [hEffect, heq]

/-- Binary Walsh character on the three-bit computational labels. -/
def walshSign (x a : Fin 8) : ℤ :=
  (-1) ^ ((x.val % 2) * (a.val % 2) +
    (x.val / 2 % 2) * (a.val / 2 % 2) + (x.val / 4 % 2) * (a.val / 4 % 2))

private theorem walshSign_comm (i j : Fin 8) : walshSign i j = walshSign j i := by
  unfold walshSign
  rw [Nat.mul_comm (i.val % 2), Nat.mul_comm (i.val / 2 % 2), Nat.mul_comm (i.val / 4 % 2)]

private theorem walshSign_sq (i j : Fin 8) : walshSign i j * walshSign i j = 1 := by
  revert i j
  decide

private theorem walshSign_gram (i j : Fin 8) :
    (∑ k : Fin 8, walshSign i k * walshSign j k) = if i = j then 8 else 0 := by
  revert i j
  decide

private def walshScale : ℂ := (((Real.sqrt 8)⁻¹ : ℝ) : ℂ)

private theorem walshScale_sq : walshScale ^ 2 = (8 : ℂ)⁻¹ := by
  have h : (Real.sqrt 8)⁻¹ ^ 2 = (8 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [walshScale, ← Complex.ofReal_pow, h, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- The normalized eight-point Walsh transform as a complex matrix. -/
def walshBasis : Matrix (Fin 8) (Fin 8) ℂ :=
  fun x a => walshScale * (walshSign x a : ℂ)

private theorem walshBasis_self_adjoint : walshBasisᴴ = walshBasis := by
  ext i j
  simp [Matrix.conjTranspose_apply, walshBasis, walshScale, walshSign_comm]

private theorem walshBasis_mul_adjoint : walshBasis * walshBasisᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hGram :
      (∑ k : Fin 8, (walshSign i k : ℂ) * (walshSign j k : ℂ)) =
        if i = j then 8 else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℂ)) (walshSign_gram i j)
    by_cases hh : i = j <;> simpa [Int.cast_sum, Int.cast_mul, hh] using h
  calc
    (∑ k : Fin 8, walshBasis i k * walshBasisᴴ k j) =
        walshScale ^ 2 * (∑ k : Fin 8, (walshSign i k : ℂ) * (walshSign j k : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp [Matrix.conjTranspose_apply, walshBasis, walshScale]
      ring
    _ = if i = j then 1 else 0 := by
      rw [hGram, walshScale_sq]
      split_ifs <;> norm_num

private theorem walshBasis_flat (i a : Fin 8) :
    walshBasis i a * star (walshBasis i a) = ((8 : ℝ)⁻¹ : ℂ) := by
  have hSign : (walshSign i a : ℂ) * (walshSign i a : ℂ) = 1 := by
    exact_mod_cast walshSign_sq i a
  have hStar : star (walshBasis i a) = walshBasis i a := by
    simp [walshBasis, walshScale]
  rw [hStar, walshBasis]
  calc
    (walshScale * (walshSign i a : ℂ)) * (walshScale * (walshSign i a : ℂ)) =
        walshScale ^ 2 * ((walshSign i a : ℂ) * (walshSign i a : ℂ)) := by ring
    _ = ((8 : ℝ)⁻¹ : ℂ) := by simp [walshScale_sq, hSign]

/-- The eight equally likely Walsh sign inputs give optimal one-copy success
`1 - 7 * η / 8`, attained by the Walsh measurement. -/
theorem walsh_eight_optimal_success (η : ℝ) (hη : η ∈ Set.Icc 0 1) :
    (∀ E : Fin 8 → Matrix (Fin 8) (Fin 8) ℂ,
      (∀ a, (E a).PosSemidef) → (∑ a, E a = 1) →
        dephasedSuccess walshBasis η E ≤ 1 - 7 * η / 8) ∧
    (∀ a : Fin 8, (basisProjector walshBasis a).PosSemidef) ∧
    (∑ a : Fin 8, basisProjector walshBasis a) = 1 ∧
    dephasedSuccess walshBasis η (basisProjector walshBasis) = 1 - 7 * η / 8 := by
  have hRev : walshBasisᴴ * walshBasis = 1 := by
    rw [walshBasis_self_adjoint]
    simpa only [walshBasis_self_adjoint] using walshBasis_mul_adjoint
  have h := optimal_dephasing_success (d := 8) (by decide) η hη walshBasis
    walshBasis_mul_adjoint hRev (by simpa using walshBasis_flat)
  have hValue : 1 - η + η / ((8 : ℕ) : ℝ) = 1 - 7 * η / 8 := by
    norm_num; ring
  simpa only [hValue] using h

/-- Each Walsh projector has uniform computational diagonal, which is the
entire reduced output at full pinching. -/
theorem walsh_eight_dephased_state (η : ℝ) (a : Fin 8) :
    dephase η (basisProjector walshBasis a) =
      ((1 - η : ℝ) : ℂ) • basisProjector walshBasis a +
        (η : ℂ) • (((8 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ)) := by
  have hFlat : ∀ i a, walshBasis i a * star (walshBasis i a) = (((8 : ℕ) : ℝ)⁻¹ : ℂ) := by
    simpa using walshBasis_flat
  rw [dephase, pinch_basisProjector walshBasis hFlat]; norm_num

end

end D5.S3.Quantum.Measurement.FlatBasisDephasingDiscrimination
