/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity
   generality: G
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

private theorem F_hermitian : Fᴴ = F := by
  rw [F, diagonal_conjTranspose]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi]

private theorem F_mul_F : F * F = F := by
  unfold F
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi]

private theorem T_hermitian : Tᴴ = T := by
  simp [T, F_hermitian]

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

private theorem H_hermitian {P : Mat} (hP : Pᴴ = P) : (H P)ᴴ = H P := by
  simp [H, conjTranspose_mul, hP, F_hermitian, mul_assoc]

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

/-- The R410 weighted Hermitian form, linear in its second matrix argument. -/
noncomputable def weightedForm (x : ℝ) (P M N : Mat) : ℂ :=
  trace ((F * M)ᴴ * (F * N) * singletWeight x P) +
  trace ((T * M)ᴴ * (T * N) * tripletWeight x P)

private theorem trace_R_mul (M : Mat) : trace (R * M) = signedTrace M := by
  simp only [R, T, sub_mul, one_mul, trace_sub, trace_F_mul]
  simp [trace, signedTrace, Fin.sum_univ_four]
  ring

private theorem weightedForm_Z (x : ℝ) {P M : Mat} (hP : Pᴴ = P) (hPP : P * P = P)
    (hM : M * P = M) (hx : x ≠ 0) (ha : alpha x P ≠ 0) (hb : beta x P ≠ 0) :
    weightedForm x P M (Z x P) = star (signedTrace M) := by
  have hPM : P * Mᴴ = Mᴴ := by
    simpa only [conjTranspose_mul, hP] using congrArg Matrix.conjTranspose hM
  have hR : Rᴴ = R := by simp [R, T_hermitian, F_hermitian]
  rw [weightedForm, mul_assoc _ (F * Z x P), mul_assoc _ (T * Z x P),
    singlet_normal x hP hPP ha, triplet_normal x hP hPP hx hb,
    conjTranspose_mul, conjTranspose_mul, F_hermitian, T_hermitian,
    mul_neg, trace_neg, mul_assoc (Mᴴ) F, ← mul_assoc F F, F_mul_F,
    mul_assoc (Mᴴ) T, ← mul_assoc T T, T_mul_T, add_comm _ _, ← sub_eq_add_neg,
    ← trace_sub]
  rw [← mul_sub, ← sub_mul, ← R, ← mul_assoc, trace_mul_comm _ P, ← mul_assoc, hPM,
    ← hR, ← conjTranspose_mul, trace_conjTranspose, trace_R_mul]

/-- The normal equations give the signed-trace representer throughout the closed overlap interval. -/
private theorem weightedForm_Z_of_one_lt (x : ℝ) {P M : Mat} (hP : Pᴴ = P)
    (hPP : P * P = P) (hM : M * P = M) (hx : 1 < x) :
    weightedForm x P M (Z x P) = star (signedTrace M) := by
  obtain ⟨hx', ha, hb⟩ := normal_denominators_pos x hP hPP hx
  exact weightedForm_Z x hP hPP hM hx'.ne' ha.ne' hb.ne'

private theorem trace_self_weights {P M : Mat} (hP : Pᴴ = P) (hM : M * P = M) :
    trace (Mᴴ * M * P) = trace (Mᴴ * M) ∧
      trace (Mᴴ * M * H P) = trace (Mᴴ * M * F) := by
  have hPM : P * Mᴴ = Mᴴ := by
    simpa only [conjTranspose_mul, hP] using congrArg Matrix.conjTranspose hM
  constructor
  · rw [mul_assoc, hM]
  · calc
      trace (Mᴴ * M * H P) = trace ((Mᴴ * (M * P) * F) * P) := by simp [H, mul_assoc]
      _ = trace (Mᴴ * M * F) := by
        rw [hM, trace_mul_comm _ P, ← mul_assoc, ← mul_assoc, hPM]

private theorem trace_self (M : Mat) : trace (Mᴴ * M) = (frobSq M : ℂ) := by
  change trace (Mᴴ * M) = Complex.ofRealHom (frobSq M)
  simp only [trace, diag, mul_apply, conjTranspose_apply, ← starRingEnd_apply,
    ← Complex.normSq_eq_conj_mul_self, frobSq, map_sum]
  exact Finset.sum_comm

private theorem trace_self_F (M : Mat) :
    trace (Mᴴ * M * F) = (∑ k, Complex.normSq (M k 0) : ℝ) := by
  change trace (Mᴴ * M * F) = Complex.ofRealHom (∑ k, Complex.normSq (M k 0))
  rw [trace_mul_comm _ F, trace_F_mul]
  simp only [mul_apply, conjTranspose_apply, ← starRingEnd_apply,
    ← Complex.normSq_eq_conj_mul_self, map_sum]
  rfl

/-- On the right support, the R410 form has exactly the diagonal energy from R409. -/
private theorem weightedForm_self (x : ℝ) {P M : Mat} (hP : Pᴴ = P) (hM : M * P = M) :
    weightedForm x P M M = (weightedFrobSq x M : ℂ) := by
  have hFM : (F * M) * P = F * M := by rw [mul_assoc, hM]
  have hTM : (T * M) * P = T * M := by rw [mul_assoc, hM]
  obtain ⟨hFP, hFH⟩ := trace_self_weights hP hFM
  obtain ⟨hTP, hTH⟩ := trace_self_weights hP hTM
  rw [weightedForm, singletWeight, tripletWeight, mul_add, mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_sub, trace_smul, trace_smul,
    trace_smul, hFP, hFH, hTP, hTH, trace_self, trace_self, trace_self_F, trace_self_F]
  apply Complex.ext
  · norm_num [frobSq, weightedFrobSq, mixedSq, tripletSq, F, T, sub_mul, diagonal_mul,
      Matrix.sub_apply, Fin.sum_univ_four, Fin.sum_univ_three, Complex.mul_re, Complex.add_re,
      Complex.sub_re]
    ring
  · simp [Complex.add_im, Complex.sub_im, Complex.mul_im]

private theorem weightedFrobSq_Z (x : ℝ) {P : Mat} (hP : Pᴴ = P)
    (hPP : P * P = P) (hx : 1 < x) :
    signedTrace (Z x P) = (weightedFrobSq x (Z x P) : ℂ) := by
  have hZ := Z_mul_projection x hPP
  have h := (weightedForm_Z_of_one_lt x hP hPP hZ hx).symm.trans (weightedForm_self x hP hZ)
  rw [← star_star (signedTrace (Z x P)), h, Complex.star_def, Complex.conj_ofReal]

private theorem weightedForm_Z_at_sharpSlope {P M : Mat} (hP : Pᴴ = P)
    (hPP : P * P = P) (hM : M * P = M) :
    weightedForm sharpSlope P M (Z sharpSlope P) = star (signedTrace M) := by
  apply weightedForm_Z_of_one_lt sharpSlope hP hPP hM
  have hs : (3 : ℝ) < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold sharpSlope
  linarith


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

private theorem sharpProjection_denominators_pos {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    0 < sharpSlope - 1 + 3 * τ ∧ 0 < sharpSlope - τ ∧ 0 < 4 * sharpSlope - 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith [one_lt_sharpSlope]

/-- The dual weight obtained by taking the trace against the right-support projection.
The rank contributes through its real cast, so the formula also applies to rank zero. -/
noncomputable def sharpProjectionDualWeight (r : ℕ) (τ : ℝ) : ℝ :=
  τ / (sharpSlope - 1 + 3 * τ) + ((r : ℝ) - τ) / sharpSlope +
    (τ - τ ^ 2) / (sharpSlope * (sharpSlope - τ))

private theorem sharpProjectionDualWeight_eq (r : ℕ) {τ : ℝ} (hτ₁ : τ ≤ 1) :
    sharpProjectionDualWeight r τ =
      τ / (sharpSlope - 1 + 3 * τ) + ((r : ℝ) - 1) / sharpSlope +
        (1 - τ) / (sharpSlope - τ) := by
  have hb : 0 < sharpSlope - τ := by linarith [one_lt_sharpSlope]
  unfold sharpProjectionDualWeight
  rw [add_assoc, add_assoc]
  congr 1
  field_simp [sharpSlope_pos.ne', hb.ne']
  ring

/-- The exact scalar remainder in the R410 projection square completion. -/
private theorem sharpProjection_gap (r : ℕ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    2 - sharpProjectionDualWeight r τ =
      (2 - (r : ℝ)) / sharpSlope +
        (sharpSlope - 1) * (1 - 4 * τ) ^ 2 /
          ((sharpSlope - 1 + 3 * τ) * (sharpSlope - τ) * (4 * sharpSlope - 1)) := by
  rw [sharpProjectionDualWeight_eq r hτ₁]
  linarith only [sharpSlope_normalization,
    D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal.dual_weight_gap sharpSlope τ one_lt_sharpSlope hτ₀ hτ₁,
    show (1 : ℝ) / sharpSlope - ((r : ℝ) - 1) / sharpSlope =
      (2 - (r : ℝ)) / sharpSlope by ring]

private theorem sharpProjection_rank_gap_le (r : ℕ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    (2 - (r : ℝ)) / sharpSlope ≤ 2 - sharpProjectionDualWeight r τ := by
  obtain ⟨ha, hb, hc⟩ := sharpProjection_denominators_pos hτ₀ hτ₁
  rw [sharpProjection_gap r hτ₀ hτ₁]
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (sub_nonneg.mpr one_lt_sharpSlope.le) (sq_nonneg _))
    (mul_nonneg (mul_nonneg ha.le hb.le) hc.le))

private theorem sharpProjection_gap_nonneg {r : ℕ} (hr : r ≤ 2) {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    0 ≤ 2 - sharpProjectionDualWeight r τ := by
  have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  exact (div_nonneg (sub_nonneg.mpr hr') sharpSlope_pos.le).trans
    (sharpProjection_rank_gap_le r hτ₀ hτ₁)

private theorem sharpProjectionDualWeight_le_two {r : ℕ} (hr : r ≤ 2) {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    sharpProjectionDualWeight r τ ≤ 2 :=
  sub_nonneg.mp (sharpProjection_gap_nonneg hr hτ₀ hτ₁)

end D5.S3.Quantum.QuantumChannels.CyclicPauli

open Matrix
open scoped InnerProductSpace

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.ProjectionNormal

abbrev SectorSpace := EuclideanSpace ℂ Site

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

private theorem trace_rightSupport (A : Mat) : trace (rightSupport A) = (A.rank : ℂ) := by
  rw [trace_idempotent_eq_rank (rightSupport_idempotent A), rightSupport_rank]

/-- The unit coordinate vector of the singlet in the fixed sector frame. -/
noncomputable def e0 : SectorSpace := EuclideanSpace.single 0 1

private theorem overlap_eq_norm_sq {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) :
    overlap P = ‖P.toEuclideanLin e0‖ ^ 2 := by
  have hcol (k : Site) : (P.toEuclideanLin e0) k = P k 0 := by
    rw [Matrix.toLpLin_apply]
    simp [e0, mulVec, dotProduct, PiLp.single_apply]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hcol, Complex.sq_norm]
  have hdiag : P 0 0 = ∑ k, (Complex.normSq (P k 0) : ℂ) := by
    calc
      P 0 0 = (Pᴴ * P) 0 0 := by rw [hP, hPP]
      _ = _ := by simp only [Matrix.mul_apply, conjTranspose_apply,
        ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self]
  have hre := congrArg Complex.reAddGroupHom hdiag
  rw [map_sum] at hre
  exact hre

private theorem trace_H_eq_norm_sq {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) :
    trace (P * F * P) = (↑(‖P.toEuclideanLin e0‖ ^ 2) : ℂ) := by
  rw [← H, trace_H hP hPP, overlap_eq_norm_sq hP hPP]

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
      (↑(overlap (rightSupport A) / alpha x (rightSupport A) +
        ((A.rank : ℝ) - overlap (rightSupport A)) / x +
        (overlap (rightSupport A) - overlap (rightSupport A) ^ 2) /
          (x * beta x (rightSupport A))) : ℂ) := by
  rw [signedTrace_Z x (rightSupport_hermitian A) (rightSupport_idempotent A), rightSupport_rank]

private theorem signedTrace_Z_sharp (A : Mat) :
    signedTrace (Z sharpSlope (rightSupport A)) =
      (sharpProjectionDualWeight A.rank (overlap (rightSupport A)) : ℂ) := by
  rw [signedTrace_Z_rightSupport]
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

/-- The trace bridge supplies the concrete support and scalar premises of R411's
weighted completion for every matrix of complex rank at most two. -/
private theorem sharp_sector_deficit_nonneg {A : Mat} (hr : A.rank ≤ 2) :
    0 ≤ sharpSlope * frobSq A - (pairing sector2 A).re / 2 := by
  let P := rightSupport A
  have hP : Pᴴ = P := rightSupport_hermitian A
  have hPP : P * P = P := rightSupport_idempotent A
  obtain ⟨hx, ha, hb⟩ := normal_denominators_pos sharpSlope hP hPP one_lt_sharpSlope
  obtain ⟨hlo, hhi⟩ := overlap_mem_unitInterval hP hPP
  refine sector_deficit_nonneg_of_row_multipliers sharpSlope
    (sharpProjectionDualWeight A.rank (overlap P)) A (Z sharpSlope P) P
    one_lt_sharpSlope.le hP (mul_rightSupport A) (Z_mul_projection sharpSlope hPP)
    ?_ ?_ (signedTrace_Z_sharp A) (sharpProjectionDualWeight_le_two hr hlo hhi)
  · simpa only [singletProjection_eq_F, singletWeight, H, Complex.ofReal_sub,
      Complex.ofReal_one] using
      singlet_normal sharpSlope hP hPP ha.ne'
  · simpa only [singletProjection_eq_F, tripletProjection_eq_T, tripletWeight, H] using
      triplet_normal sharpSlope hP hPP hx.ne' hb.ne'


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
