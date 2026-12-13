/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity
   mirror-E: none(waiver:kernel-checked-inner-product-proof)
   anchors: []
   utility: none
   digest: Right-support compression gives the sharp two-positive cutoff and normalized Choi floor for cyclic Pauli double commutators. -/

import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.ProjectionNormal

abbrev Mat := Matrix Site Site ℂ

/-- The coordinate projector onto the singlet line in the R409 sector frame. -/
noncomputable def F : Mat := diagonal fun i => if i = 0 then 1 else 0

noncomputable def T : Mat := 1 - F
noncomputable def R : Mat := T - F

noncomputable def H (P : Mat) : Mat := P * F * P
noncomputable def overlap (P : Mat) : ℝ := (P 0 0).re

private theorem F_mul_F : F * F = F := by
  unfold F
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi]

private theorem F_mul_T : F * T = 0 := by
  simp [T, mul_sub, F_mul_F]

private theorem T_mul_F : T * F = 0 := by
  simp [T, sub_mul, F_mul_F]

private theorem T_mul_T : T * T = T := by
  calc
    T * T = (1 - F) * T := rfl
    _ = T := by rw [sub_mul, one_mul, F_mul_T, sub_zero]

private theorem F_mul_mul_F (M : Mat) : F * M * F = M 0 0 • F := by
  ext i j
  simp only [F, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [hi]
  · simp [diagonal_apply_ne _ hij]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all

private theorem trace_F_mul (M : Mat) : trace (F * M) = M 0 0 := by
  simp [trace, F, diagonal_mul]

private theorem overlap_cast {P : Mat} (hP : Pᴴ = P) :
    (overlap P : ℂ) = P 0 0 := by
  have hreality : star (P 0 0) = P 0 0 := congrArg (fun M : Mat => M 0 0) hP
  apply Complex.ext
  · exact Complex.ofReal_re _
  · have him : -(P 0 0).im = (P 0 0).im := congrArg Complex.im hreality
    rw [Complex.ofReal_im]
    linarith

private theorem trace_F_mul_projection {P : Mat} (hP : Pᴴ = P) :
    trace (F * P) = (overlap P : ℂ) := by
  rw [trace_F_mul, overlap_cast hP]

private theorem trace_H {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) :
    trace (H P) = (overlap P : ℂ) := by
  rw [H, trace_mul_comm (P * F) P, ← mul_assoc, hPP, trace_mul_comm P F,
    trace_F_mul_projection hP]

private theorem projection_mul_H {P : Mat} (hPP : P * P = P) :
    P * H P = H P := by
  rw [H, ← mul_assoc P (P * F) P, ← mul_assoc P P F, hPP]

private theorem H_mul_projection {P : Mat} (hPP : P * P = P) :
    H P * P = H P := by
  rw [H, mul_assoc, hPP]

private theorem F_projection_mul_H {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) :
    F * P * H P = (overlap P : ℂ) • (F * P) := by
  calc
    F * P * H P = (F * (P * P) * F) * P := by simp [H, mul_assoc]
    _ = _ := by rw [hPP, F_mul_mul_F, Matrix.smul_mul, ← overlap_cast hP]

private theorem H_mul_H {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) :
    H P * H P = (overlap P : ℂ) • H P := by
  calc
    H P * H P = P * (F * P * H P) := by simp [H, mul_assoc]
    _ = _ := by rw [F_projection_mul_H hP hPP, Matrix.mul_smul, ← mul_assoc, H]

private theorem trace_F_mul_H {P : Mat} (hP : Pᴴ = P) :
    trace (F * H P) = ((overlap P : ℂ) ^ 2) := by
  calc
    trace (F * H P) = trace ((F * P * F) * P) := by simp [H, mul_assoc]
    _ = _ := by rw [F_mul_mul_F, Matrix.smul_mul, trace_smul, smul_eq_mul,
      trace_F_mul, overlap_cast hP, pow_two]

private theorem overlap_nonneg {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) :
    0 ≤ overlap P := by
  have hdiag : P 0 0 = ∑ k, (Complex.normSq (P k 0) : ℂ) := by
    calc
      P 0 0 = (Pᴴ * P) 0 0 := by rw [hP, hPP]
      _ = _ := by simp only [Matrix.mul_apply, conjTranspose_apply,
        ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self]
  have hre := congrArg Complex.reAddGroupHom hdiag
  rw [map_sum] at hre
  change 0 ≤ Complex.reAddGroupHom (P 0 0)
  rw [hre]
  exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (P k 0)

private theorem overlap_mem_unitInterval {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) :
    0 ≤ overlap P ∧ overlap P ≤ 1 := by
  have hQ : (1 - P)ᴴ = 1 - P := by simp [hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp [sub_mul, mul_sub, hPP]
  have h := overlap_nonneg hQ hQQ
  simpa [overlap, Matrix.sub_apply, Complex.sub_re, Matrix.one_apply, sub_nonneg] using
    (show 0 ≤ overlap P ∧ 0 ≤ overlap (1 - P) from ⟨overlap_nonneg hP hPP, h⟩)

noncomputable def alpha (x : ℝ) (P : Mat) : ℝ := x - 1 + 3 * overlap P
noncomputable def beta (x : ℝ) (P : Mat) : ℝ := x - overlap P

noncomputable def singletWeight (x : ℝ) (P : Mat) : Mat :=
  ((x : ℂ) - 1) • P + (3 : ℂ) • H P

noncomputable def tripletWeight (x : ℝ) (P : Mat) : Mat :=
  (x : ℂ) • P - H P

/-- The R410 representer, with division by real scalars written as inverse scalar action. -/
noncomputable def Z (x : ℝ) (P : Mat) : Mat :=
  (-(alpha x P : ℂ)⁻¹) • (F * P) + (x : ℂ)⁻¹ • (T * P) + ((x : ℂ) * (beta x P : ℂ))⁻¹ • (T * H P)

private theorem Z_mul_projection (x : ℝ) {P : Mat} (hPP : P * P = P) :
    Z x P * P = Z x P := by
  simp only [Z, add_mul, Matrix.smul_mul, mul_assoc, hPP, H_mul_projection hPP]

private theorem singlet_normal (x : ℝ) {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P)
    (ha : alpha x P ≠ 0) : F * Z x P * singletWeight x P = -(F * P) := by
  have hFZ : F * Z x P = (-(alpha x P : ℂ)⁻¹) • (F * P) := by
    simp only [Z, mul_add, Matrix.mul_smul, ← mul_assoc, F_mul_F, F_mul_T, zero_mul,
      smul_zero, add_zero]
  have hweight : (F * P) * singletWeight x P = (alpha x P : ℂ) • (F * P) := by
    rw [singletWeight, mul_add, Matrix.mul_smul, Matrix.mul_smul,
      mul_assoc F P P, hPP, F_projection_mul_H hP hPP, smul_smul, ← add_smul]
    simp only [alpha, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hFZ, Matrix.smul_mul, hweight, smul_smul, neg_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha), neg_smul,
    one_smul]

private theorem triplet_normal (x : ℝ) {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P)
    (hx : x ≠ 0) (hb : beta x P ≠ 0) :
    T * Z x P * tripletWeight x P = T * P := by
  have hTZ : T * Z x P = (x : ℂ)⁻¹ • (T * P) + ((x : ℂ) * (beta x P : ℂ))⁻¹ • (T * H P) := by
    simp only [Z, mul_add, Matrix.mul_smul, ← mul_assoc, T_mul_T, T_mul_F, zero_mul,
      smul_zero, zero_add]
  have hPweight : (T * P) * tripletWeight x P = (x : ℂ) • (T * P) - T * H P := by
    rw [tripletWeight, mul_sub, Matrix.mul_smul, mul_assoc T P P, hPP,
      mul_assoc T P (H P), projection_mul_H hPP]
  have hHweight : (T * H P) * tripletWeight x P = (beta x P : ℂ) • (T * H P) := by
    rw [tripletWeight, mul_sub, Matrix.mul_smul, mul_assoc T (H P) P, H_mul_projection hPP,
      mul_assoc T (H P) (H P), H_mul_H hP hPP, Matrix.mul_smul, ← sub_smul]
    simp [beta]
  rw [hTZ, add_mul, Matrix.smul_mul, Matrix.smul_mul, hPweight, hHweight, smul_sub,
    smul_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx), one_smul]
  have hcancel : ((x : ℂ) * (beta x P : ℂ))⁻¹ * (beta x P : ℂ) = (x : ℂ)⁻¹ := by
    field_simp [Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hb]
  rw [hcancel, sub_add_cancel]

private theorem normal_denominators_pos (x : ℝ) {P : Mat} (hP : Pᴴ = P)
    (hPP : P * P = P) (hx : 1 < x) : 0 < x ∧ 0 < alpha x P ∧ 0 < beta x P := by
  obtain ⟨hlo, hhi⟩ := overlap_mem_unitInterval hP hPP
  unfold alpha beta
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem trace_R_mul (M : Mat) : trace (R * M) = signedTrace M := by
  simp only [R, T, sub_mul, one_mul, trace_sub, trace_F_mul]
  simp [trace, signedTrace, Fin.sum_univ_four]
  ring

end D5.S3.Quantum.QuantumChannels.CyclicPauli.ProjectionNormal

open scoped BigOperators
open ComplexConjugate

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.WeightedCompletion

variable {ι : Type*} [Fintype ι]

/-- Entrywise quadratic form with real weights. -/
def quadratic (w : ι → ℝ) (A : ι → ℂ) : ℝ :=
  ∑ i, w i * Complex.normSq (A i)

/-- Weighted pairing, conjugate-linear in the first entry. -/
def pairing (w : ι → ℝ) (Z A : ι → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * (conj (Z i) * A i)

private theorem quadratic_nonneg (w : ι → ℝ) (A : ι → ℂ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ quadratic w A :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Complex.normSq_nonneg _)

private theorem pairing_self (w : ι → ℝ) (Z : ι → ℂ) :
    pairing w Z Z = (quadratic w Z : ℂ) := by
  unfold pairing quadratic
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_eq_conj_mul_self]

private theorem normSq_shift (a z c : ℂ) :
    Complex.normSq (a - c * z) =
      Complex.normSq a - 2 * (conj c * (conj z * a)).re +
        Complex.normSq c * Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem quadratic_shift (w : ι → ℝ) (A Z : ι → ℂ) (c : ℂ) :
    quadratic w (fun i => A i - c * Z i) =
      quadratic w A - 2 * (conj c * pairing w Z A).re +
        Complex.normSq c * quadratic w Z := by
  unfold quadratic pairing
  simp only [Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [normSq_shift, ← mul_assoc (conj c) (w i : ℂ), mul_comm (conj c) (w i : ℂ),
    mul_assoc (w i : ℂ)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The square completion requires the pairing at A and the real value of Q at Z. -/
private theorem complete (w : ι → ℝ) (A Z : ι → ℂ) (ell : ℂ) (delta : ℝ)
    (hpair : pairing w Z A = ell) (hdelta : quadratic w Z = delta) :
    quadratic w A - Complex.normSq ell / 2 =
      quadratic w (fun i => A i - (ell / 2) * Z i) +
        (2 - delta) * Complex.normSq ell / 4 := by
  rw [quadratic_shift, hpair, hdelta]
  have hhalf (z : ℂ) : z / 2 = (1 / 2 : ℝ) * z := by
    push_cast
    ring
  rw [hhalf]
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

end D5.S3.Quantum.QuantumChannels.CyclicPauli.WeightedCompletion

open scoped BigOperators
open Matrix
open ComplexConjugate

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

/-- The singlet, mixed and triplet entry weights in the R409 sector coordinates. -/
def sectorWeight (x : ℝ) (ij : Site × Site) : ℝ :=
  if ij.1 = 0 then
    if ij.2 = 0 then x + 2 else x - 1
  else
    if ij.2 = 0 then x - 1 else x

/-- The sector pairing uses conjugation in Z and is linear in A. -/
def sectorWeightedPair (x : ℝ) (Z A : Matrix Site Site ℂ) : ℂ :=
  WeightedCompletion.pairing (sectorWeight x) (fun ij => Z ij.1 ij.2) (fun ij => A ij.1 ij.2)

/-- The entrywise multiplication by sector weights on the representer. -/
def sectorWeightedEntries (x : ℝ) (Z : Matrix Site Site ℂ) : Matrix Site Site ℂ :=
  Matrix.of fun i j => (sectorWeight x (i, j) : ℂ) * Z i j

/-- The diagonal matrix whose trace pairing gives the signed trace. -/
def signedTraceMatrix : Matrix Site Site ℂ :=
  Matrix.diagonal fun i => if i = 0 then -1 else 1

def singletProjection : Matrix Site Site ℂ :=
  Matrix.diagonal fun i => if i = 0 then 1 else 0

def tripletProjection : Matrix Site Site ℂ :=
  Matrix.diagonal fun i => if i = 0 then 0 else 1

private theorem sectorWeightedEntries_eq_blocks (x : ℝ) (Z : Matrix Site Site ℂ) :
    sectorWeightedEntries x Z =
      ((((x - 1 : ℝ) : ℂ) • (singletProjection * Z)) +
        (3 : ℂ) • (singletProjection * Z * singletProjection)) +
      ((x : ℂ) • (tripletProjection * Z) - tripletProjection * Z * singletProjection) := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [sectorWeightedEntries, sectorWeight, singletProjection, tripletProjection,
      hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul, add_mul]
  ring

/-- R410's two row multiplier identities give the compressed representer. -/
private theorem compression_of_row_multipliers (x : ℝ) (Z P : Matrix Site Site ℂ)
    (hZ : Z * P = Z)
    (hF : (singletProjection * Z) *
      (((x - 1 : ℝ) : ℂ) • P + (3 : ℂ) • (P * singletProjection * P)) =
        -(singletProjection * P))
    (hT : (tripletProjection * Z) * ((x : ℂ) • P - P * singletProjection * P) =
      tripletProjection * P) :
    sectorWeightedEntries x Z * P = signedTraceMatrix * P := by
  have hsigned : signedTraceMatrix = tripletProjection - singletProjection := by
    ext i j
    simp only [signedTraceMatrix, tripletProjection, singletProjection, Matrix.sub_apply,
      Matrix.diagonal_apply]
    split
    · split <;> simp
    · simp
  rw [sectorWeightedEntries_eq_blocks, hsigned, Matrix.sub_mul,
    sub_eq_add_neg (tripletProjection * P) (singletProjection * P),
    add_comm (tripletProjection * P)]
  rw [← hF, ← hT]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, hZ]
  simp only [← Matrix.mul_assoc Z P, hZ]

private theorem sectorWeightedPair_eq_trace (x : ℝ) (Z A : Matrix Site Site ℂ) :
    sectorWeightedPair x Z A = Matrix.trace ((sectorWeightedEntries x Z)ᴴ * A) := by
  rw [Matrix.trace_mul_comm]
  simp [sectorWeightedPair, WeightedCompletion.pairing, sectorWeightedEntries,
    Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm, mul_left_comm]

private theorem signedTrace_eq_trace (A : Matrix Site Site ℂ) :
    signedTrace A = Matrix.trace (signedTraceMatrix * A) := by
  simp [signedTrace, signedTraceMatrix, Matrix.trace, Fin.sum_univ_four]

/-- The right-compressed weighted entries represent the signed trace on the support. -/
private theorem sectorWeightedPair_of_compression (x : ℝ) (Z A P : Matrix Site Site ℂ)
    (hP : Pᴴ = P) (hA : A * P = A)
    (hZ : sectorWeightedEntries x Z * P = signedTraceMatrix * P) :
    sectorWeightedPair x Z A = signedTrace A := by
  have hR : signedTraceMatrixᴴ = signedTraceMatrix := by
    rw [signedTraceMatrix, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (if i = 0 then (-1 : ℂ) else 1) = _
    split <;> simp
  have hZ' : P * (sectorWeightedEntries x Z)ᴴ = P * signedTraceMatrix := by
    simpa only [Matrix.conjTranspose_mul, hP, hR] using congrArg Matrix.conjTranspose hZ
  rw [sectorWeightedPair_eq_trace, signedTrace_eq_trace, ← hA]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ P, ← Matrix.mul_assoc P, hZ',
    Matrix.mul_assoc P, Matrix.trace_mul_comm P, Matrix.mul_assoc signedTraceMatrix]

private theorem weightedFrobSq_eq_quadratic (x : ℝ) (A : Matrix Site Site ℂ) :
    weightedFrobSq x A =
      WeightedCompletion.quadratic (sectorWeight x) (fun ij => A ij.1 ij.2) := by
  norm_num [weightedFrobSq, mixedSq, tripletSq, WeightedCompletion.quadratic, sectorWeight,
    Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

private theorem weightedFrobSq_nonneg (x : ℝ) (A : Matrix Site Site ℂ) (hx : 1 ≤ x) :
    0 ≤ weightedFrobSq x A := by
  rw [weightedFrobSq_eq_quadratic]
  apply WeightedCompletion.quadratic_nonneg
  intro ij
  unfold sectorWeight
  split <;> split <;> linarith

private theorem weightedFrobSq_eq_delta (x delta : ℝ) (Z : Matrix Site Site ℂ)
    (hpair : sectorWeightedPair x Z Z = signedTrace Z)
    (htrace : signedTrace Z = (delta : ℂ)) :
    weightedFrobSq x Z = delta := by
  have h := congrArg Complex.re (hpair.trans htrace)
  simpa [sectorWeightedPair, WeightedCompletion.pairing_self, ← weightedFrobSq_eq_quadratic] using h

/-- R410's weighted square in the actual coordinates of R409. -/
private theorem weighted_quadratic_completion (x delta : ℝ) (A Z : Matrix Site Site ℂ)
    (hpair : sectorWeightedPair x Z A = signedTrace A)
    (hdelta : weightedFrobSq x Z = delta) :
    weightedFrobSq x A - Complex.normSq (signedTrace A) / 2 =
      weightedFrobSq x (A - (signedTrace A / 2) • Z) +
        (2 - delta) * Complex.normSq (signedTrace A) / 4 := by
  simpa only [weightedFrobSq_eq_quadratic, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
    WeightedCompletion.complete (sectorWeight x) (fun ij => A ij.1 ij.2)
      (fun ij => Z ij.1 ij.2) (signedTrace A) delta hpair
      ((weightedFrobSq_eq_quadratic x Z).symm.trans hdelta)

/-- Substitute the weighted square into R409's two transpose residuals. -/
private theorem sector_weighted_completion (x delta : ℝ) (A Z : Matrix Site Site ℂ)
    (hpair : sectorWeightedPair x Z A = signedTrace A)
    (hdelta : weightedFrobSq x Z = delta) :
    x * frobSq A - (pairing sector2 A).re / 2 =
      weightedFrobSq x (A - (signedTrace A / 2) • Z) +
        (2 - delta) * Complex.normSq (signedTrace A) / 4 +
        mixedSkewSq A / 2 + tripletSkewSq A / 2 := by
  rw [sector_square_completion, weighted_quadratic_completion x delta A Z hpair hdelta]

/-- The real scalar upper bound suffices for nonnegativity of the sector deficit. -/
private theorem sector_deficit_nonneg_of_delta_le_two (x delta : ℝ) (A Z : Matrix Site Site ℂ)
    (hx : 1 ≤ x) (hpair : sectorWeightedPair x Z A = signedTrace A)
    (hdelta : weightedFrobSq x Z = delta) (hbound : delta ≤ 2) :
    0 ≤ x * frobSq A - (pairing sector2 A).re / 2 := by
  rw [sector_weighted_completion x delta A Z hpair hdelta]
  have hgap : 0 ≤ (2 - delta) * Complex.normSq (signedTrace A) / 4 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hbound) (Complex.normSq_nonneg _)) (by norm_num)
  have hmixed : 0 ≤ mixedSkewSq A := by
    unfold mixedSkewSq
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have htriplet : 0 ≤ tripletSkewSq A := by
    unfold tripletSkewSq
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have hshift := weightedFrobSq_nonneg x (A - (signedTrace A / 2) • Z) hx
  linarith

private theorem sector_deficit_nonneg_of_compression (x delta : ℝ) (A Z P : Matrix Site Site ℂ)
    (hx : 1 ≤ x) (hP : Pᴴ = P) (hA : A * P = A) (hZ : Z * P = Z)
    (hweighted : sectorWeightedEntries x Z * P = signedTraceMatrix * P)
    (htrace : signedTrace Z = (delta : ℂ)) (hbound : delta ≤ 2) :
    0 ≤ x * frobSq A - (pairing sector2 A).re / 2 :=
  sector_deficit_nonneg_of_delta_le_two x delta A Z hx
    (sectorWeightedPair_of_compression x Z A P hP hA hweighted)
    (weightedFrobSq_eq_delta x delta Z
      (sectorWeightedPair_of_compression x Z Z P hP hZ hweighted) htrace)
    hbound

/-- The R410 multiplier interface reduces the sector estimate to the real scalar bound. -/
private theorem sector_deficit_nonneg_of_row_multipliers (x delta : ℝ) (A Z P : Matrix Site Site ℂ)
    (hx : 1 ≤ x) (hP : Pᴴ = P) (hA : A * P = A) (hZ : Z * P = Z)
    (hF : (singletProjection * Z) *
      (((x - 1 : ℝ) : ℂ) • P + (3 : ℂ) • (P * singletProjection * P)) =
        -(singletProjection * P))
    (hT : (tripletProjection * Z) * ((x : ℂ) • P - P * singletProjection * P) =
      tripletProjection * P)
    (htrace : signedTrace Z = (delta : ℂ)) (hbound : delta ≤ 2) :
    0 ≤ x * frobSq A - (pairing sector2 A).re / 2 :=
  sector_deficit_nonneg_of_compression x delta A Z P hx hP hA hZ
    (compression_of_row_multipliers x Z P hZ hF hT) htrace hbound


end D5.S3.Quantum.QuantumChannels.CyclicPauli

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal

/-- For the adapted right support, the dual weight has its uniform maximum at τ = 1/4. -/
private theorem dual_weight_gap (x τ : ℝ) (hx : 1 < x) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    4 / (4*x-1) - (τ / (x-1+3*τ) + (1-τ) / (x-τ)) =
      (x-1) * (1-4*τ)^2 / ((x-1+3*τ)*(x-τ)*(4*x-1)) := by
  have ha : 0 < x-1+3*τ := by linarith
  have hb : 0 < x-τ := by linarith
  have hc : 0 < 4*x-1 := by linarith
  field_simp [ha.ne', hb.ne', hc.ne']
  ring

end D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

private theorem one_lt_sharpSlope : 1 < sharpSlope := by
  have hs : 3 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold sharpSlope
  linarith

private theorem sharpSlope_pos : 0 < sharpSlope := zero_lt_one.trans one_lt_sharpSlope

private theorem sharpSlope_polynomial : 8 * sharpSlope ^ 2 - 10 * sharpSlope + 1 = 0 := by
  have hs : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  unfold sharpSlope
  nlinarith only [hs]

private theorem sharpSlope_normalization : 4 / (4 * sharpSlope - 1) + 1 / sharpSlope = 2 := by
  have h : 0 < 4 * sharpSlope - 1 := by linarith [one_lt_sharpSlope]
  field_simp [h.ne', sharpSlope_pos.ne']
  nlinarith only [sharpSlope_polynomial]

/-- The dual weight obtained by taking the trace against the right-support projection.
The rank contributes through its real cast, so the formula also applies to rank zero. -/
noncomputable def sharpProjectionDualWeight (r : ℕ) (τ : ℝ) : ℝ :=
  τ / (sharpSlope - 1 + 3 * τ) + ((r : ℝ) - τ) / sharpSlope +
    (τ - τ ^ 2) / (sharpSlope * (sharpSlope - τ))

private noncomputable def projectionDualWeight (x : ℝ) (r : ℕ) (τ : ℝ) : ℝ :=
  τ / (x - 1 + 3 * τ) + ((r : ℝ) - τ) / x + (τ - τ ^ 2) / (x * (x - τ))

private theorem projectionDualWeight_le_two (x : ℝ) (r k : ℕ) (τ : ℝ)
    (hx : 1 < x) (hr : r ≤ k) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hweight : 4 / (4 * x - 1) + ((k : ℝ) - 1) / x = 2) :
    projectionDualWeight x r τ ≤ 2 := by
  have hx₀ : 0 < x := by linarith
  have ha : 0 < x - 1 + 3 * τ := by linarith
  have hb : 0 < x - τ := by linarith
  have hc : 0 < 4 * x - 1 := by linarith
  have hform : projectionDualWeight x r τ =
      τ / (x - 1 + 3 * τ) + ((r : ℝ) - 1) / x + (1 - τ) / (x - τ) := by
    unfold projectionDualWeight
    field_simp [hx₀.ne', ha.ne', hb.ne']
    ring
  have hgap := Internal.dual_weight_gap x τ hx hτ₀ hτ₁
  have hoverlap : 0 ≤
      (x - 1) * (1 - 4 * τ) ^ 2 / ((x - 1 + 3 * τ) * (x - τ) * (4 * x - 1)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hx.le) (sq_nonneg _))
      (mul_nonneg (mul_nonneg ha.le hb.le) hc.le)
  have hr' : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr
  have hrank := div_le_div_of_nonneg_right (sub_le_sub_right hr' 1) hx₀.le
  linarith only [hform, hgap, hoverlap, hrank, hweight]

end D5.S3.Quantum.QuantumChannels.CyclicPauli

open Matrix
open scoped InnerProductSpace

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.ProjectionNormal

/-- The matrix of the orthogonal projection onto the complement of the right kernel. -/
noncomputable def rightSupport (A : Mat) : Mat :=
  Matrix.toEuclideanLin.symm (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection.toLinearMap

private theorem toEuclideanLin_rightSupport (A : Mat) :
    (rightSupport A).toEuclideanLin =
      (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

private theorem rightSupport_hermitian (A : Mat) : (rightSupport A)ᴴ = rightSupport A :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mp (by
    rw [toEuclideanLin_rightSupport]
    exact Submodule.starProjection_isSymmetric _)).eq

private theorem rightSupport_idempotent (A : Mat) : rightSupport A * rightSupport A = rightSupport A := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_rightSupport]
  exact ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr
    (Submodule.isIdempotentElem_starProjection (LinearMap.ker A.toEuclideanLin)ᗮ)

private theorem ker_rightSupport (A : Mat) :
    LinearMap.ker (rightSupport A).toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
  rw [toEuclideanLin_rightSupport]
  have h := Submodule.ker_starProjection (LinearMap.ker A.toEuclideanLin)ᗮ
  rw [Submodule.orthogonal_orthogonal] at h
  exact h

private theorem mul_rightSupport (A : Mat) : A * rightSupport A = A := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_rightSupport]
  ext1 v
  change A.toEuclideanLin ((LinearMap.ker A.toEuclideanLin)ᗮ.starProjection v) =
    A.toEuclideanLin v
  have hmem := Submodule.sub_starProjection_mem_orthogonal
    (K := (LinearMap.ker A.toEuclideanLin)ᗮ) v
  rw [Submodule.orthogonal_orthogonal] at hmem
  have hzero := LinearMap.mem_ker.mp hmem
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

private theorem rank_eq_finrank_range_euclidean (A : Mat) :
    A.rank = Module.finrank ℂ (LinearMap.range A.toEuclideanLin) :=
  Matrix.rank_eq_finrank_range_toLin A
    (EuclideanSpace.basisFun Site ℂ).toBasis (EuclideanSpace.basisFun Site ℂ).toBasis

private theorem rightSupport_rank (A : Mat) : (rightSupport A).rank = A.rank := by
  rw [rank_eq_finrank_range_euclidean, rank_eq_finrank_range_euclidean]
  have hp := (rightSupport A).toEuclideanLin.finrank_range_add_finrank_ker
  have ha := A.toEuclideanLin.finrank_range_add_finrank_ker
  rw [ker_rightSupport] at hp
  exact Nat.add_right_cancel (hp.trans ha.symm)

/-- An idempotent's trace counts its range dimension. -/
private theorem trace_idempotent_eq_rank {P : Mat} (hPP : P * P = P) :
    trace P = (P.rank : ℂ) := by
  have hidem : IsIdempotentElem P.toEuclideanLin := by
    change P.toEuclideanLin.comp P.toEuclideanLin = P.toEuclideanLin
    rw [← Matrix.toLpLin_mul_same, hPP]
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem P.toEuclideanLin).mpr hidem
  rw [rank_eq_finrank_range_euclidean, ← hp.trace, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq]

private theorem R_mul_F : R * F = -F := by
  have hFF : F * F = F := by
    rw [F, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  simp [R, T, sub_mul, hFF]

private theorem R_mul_T : R * T = T := by
  calc
    R * T = R * (1 - F) := rfl
    _ = T := by rw [mul_sub, mul_one, R_mul_F, R, sub_neg_eq_add, sub_add_cancel]

/-- The trace evaluation works for every Hermitian idempotent and every real slope.
For the normal equations and the weighted energy, use a slope strictly above one. -/
private theorem signedTrace_Z (x : ℝ) {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) :
    signedTrace (Z x P) =
      (↑(overlap P / alpha x P + ((P.rank : ℝ) - overlap P) / x +
        (overlap P - overlap P ^ 2) / (x * beta x P)) : ℂ) := by
  have hTP : trace (T * P) = (P.rank : ℂ) - (overlap P : ℂ) := by
    rw [T, sub_mul, one_mul, trace_sub, trace_idempotent_eq_rank hPP, trace_F_mul_projection hP]
  have hTH : trace (T * H P) = (overlap P : ℂ) - (overlap P : ℂ) ^ 2 := by
    rw [T, sub_mul, one_mul, trace_sub, trace_H hP hPP, trace_F_mul_H hP]
  rw [← trace_R_mul, Z]
  simp only [mul_add, Matrix.mul_smul, ← mul_assoc, R_mul_F, R_mul_T, neg_mul,
    trace_add, trace_smul, trace_neg, hTP, hTH, trace_F_mul_projection hP, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private theorem signedTrace_Z_rightSupport (x : ℝ) (A : Mat) :
    signedTrace (Z x (rightSupport A)) =
      (projectionDualWeight x A.rank (overlap (rightSupport A)) : ℂ) := by
  rw [signedTrace_Z x (rightSupport_hermitian A) (rightSupport_idempotent A), rightSupport_rank]
  rfl

end D5.S3.Quantum.QuantumChannels.CyclicPauli.ProjectionNormal

open Matrix

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

open ProjectionNormal

private theorem singletProjection_eq_F : singletProjection = F := rfl

private theorem tripletProjection_eq_T : tripletProjection = T := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [tripletProjection, T, F, hi]
  · simp [tripletProjection, T, F, hij]

/-- The right-support argument for both positive rank cutoffs. -/
private theorem rank_bounded_sector_deficit_nonneg (x : ℝ) (k : ℕ) {A : Mat}
    (hx : 1 < x) (hr : A.rank ≤ k)
    (hweight : 4 / (4 * x - 1) + ((k : ℝ) - 1) / x = 2) :
    0 ≤ x * frobSq A - (pairing sector2 A).re / 2 := by
  let P := rightSupport A
  have hP : Pᴴ = P := rightSupport_hermitian A
  have hPP : P * P = P := rightSupport_idempotent A
  obtain ⟨hx₀, ha, hb⟩ := normal_denominators_pos x hP hPP hx
  obtain ⟨hlo, hhi⟩ := overlap_mem_unitInterval hP hPP
  refine sector_deficit_nonneg_of_row_multipliers x
    (projectionDualWeight x A.rank (overlap P)) A (Z x P) P
    hx.le hP (mul_rightSupport A) (Z_mul_projection x hPP)
    ?_ ?_ (signedTrace_Z_rightSupport x A)
    (projectionDualWeight_le_two x A.rank k (overlap P) hx hr hlo hhi hweight)
  · simpa only [singletProjection_eq_F, singletWeight, H, Complex.ofReal_sub,
      Complex.ofReal_one] using singlet_normal x hP hPP ha.ne'
  · simpa only [singletProjection_eq_F, tripletProjection_eq_T, tripletWeight, H] using
      triplet_normal x hP hPP hx₀.ne' hb.ne'

private theorem sharp_sector_deficit_nonneg {A : Mat} (hr : A.rank ≤ 2) :
    0 ≤ sharpSlope * frobSq A - (pairing sector2 A).re / 2 :=
  rank_bounded_sector_deficit_nonneg sharpSlope 2 one_lt_sharpSlope hr
    (by simpa only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num] using
      sharpSlope_normalization)


end D5.S3.Quantum.QuantumChannels.CyclicPauli

open Matrix
open scoped ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

theorem sharp_normalizedChoi_floor (c : Bool) (t : ℝ) (ht : 0 ≤ t)
    (A : Matrix Site Site ℂ) (hr : A.rank ≤ 2) :
    ((frobSq A * ((1 - 4 * t * sharpSlope) / 16) : ℝ) : ℂ) ≤
      pairing (normalizedChoi c t) A := by
  obtain ⟨B, hBrank, hnorm, hpair⟩ := normalized_rank_test c t A
  have hB := hBrank.trans hr
  rw [hpair, hnorm, Complex.real_le_real]
  have hbound := sharp_sector_deficit_nonneg hB
  have hscaled := mul_nonneg ht hbound
  nlinarith

private theorem amplify_two_iff_sharpCutoff (c : Bool) (t : ℝ) (ht : 0 ≤ t) :
    (∀ M, M.PosSemidef → (amplify 2 c t M).PosSemidef) ↔ t ≤ sharpCutoff := by
  refine ⟨amplify_two_requires_cutoff c t, ?_⟩
  intro hcut
  apply (amplify_psd_iff_rank_test 2 c t).mpr
  intro A hr
  have hfactor := (sharpChoiValue_nonneg_iff_cutoff t).mpr hcut
  have hnorm : 0 ≤ frobSq A := by
    unfold frobSq
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  exact (Complex.zero_le_real.mpr (mul_nonneg hnorm hfactor)).trans
    (sharp_normalizedChoi_floor c t ht A hr)

theorem cyclic_qubit_amplification_iff (t : ℝ) (ht : 0 ≤ t) :
    (∀ M, M.PosSemidef → (amplify 2 true t M).PosSemidef) ↔
      t ≤ (5 - Real.sqrt 17) / 4 :=
  amplify_two_iff_sharpCutoff true t ht


end D5.S3.Quantum.QuantumChannels.CyclicPauli

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal

/-- The positive sector slope bounds every complex rank-at-most-three test. -/
theorem positive_qutrit_sector_bound (A : Matrix Site Site ℂ) (hr : A.rank ≤ 3) :
    (pairing sector2 A).re / 2 ≤ ((7 + Real.sqrt 33) / 8) * frobSq A := by
  let x : ℝ := (7 + Real.sqrt 33) / 8
  change (pairing sector2 A).re / 2 ≤ x * frobSq A
  have hs : 1 < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hx : 1 < x := by dsimp [x]; linarith
  have hpoly : 8 * x ^ 2 - 14 * x + 2 = 0 := by
    have hs_sq : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    dsimp [x]
    nlinarith only [hs_sq]
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < 4 * x - 1 := by linarith
  have hweight : 4 / (4 * x - 1) + (3 - 1 : ℝ) / x = 2 := by
    norm_num only [show (3 - 1 : ℝ) = 2 by norm_num]
    field_simp [hx₀.ne', hx₁.ne']
    nlinarith only [hpoly]
  exact sub_nonneg.mp (rank_bounded_sector_deficit_nonneg x 3 hx hr (by exact_mod_cast hweight))

end D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal
