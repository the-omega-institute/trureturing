/- GID: D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Partial-transpose spectral rigidity on the doubled-spectrum qubit-bath orbit. -/

import D5.S3.Quantum.Decoherence.QubitBathHeatOptimality
import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
import D5.S3.Quantum.Information.PartialTrace.Isometries
import D5.S3.QuantumBounds.NegativityReductionInclusionRefutation
import Mathlib.Topology.Order.IntermediateValue

/-!
The partial-transpose spectrum and negativity on the doubled thermal orbit with a prescribed
system marginal, and the attainable bath radii and negativities at fixed heat.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace QubitBathPartialTransposeSpectrum

open Matrix Complex Unitary
open scoped Kronecker MatrixOrder

open ExactQubitBathErasure (Qubit TwoQubits IsRankTwoProjection biasedQubit thermalSpectrumState
  supportedInput supported_unitary_orbit_iff bathHeat)
open QubitBathHeatOptimality (signed_bias_witness unitary_heat_iff)
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Measurement.AnticoherenceSpinCovariance (partialTrace_isometries)
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.StructuredNegativityCoincidenceRefutation (eigenvalues)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open D5.S3.QuantumBounds.NegativityReductionInclusionRefutation (negativity)

private abbrev M₂ := Matrix Qubit Qubit ℂ

private def block (X : TwoQubits) (i j : Qubit) : M₂ := fun b d => X (i, b) (j, d)
private def pauliZ : M₂ := diagonal ![1, -1]
private def reduction (X : TwoQubits) : TwoQubits := (partialTraceRight X ⊗ₖ (1 : M₂)) - X

private lemma block_mul (X Y : TwoQubits) (i j : Qubit) :
    block (X * Y) i j = block X i 0 * block Y 0 j + block X i 1 * block Y 1 j := by
  ext b d
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma block_scalar (r : ℂ) (i j : Qubit) :
    block (r • (1 : TwoQubits)) i j = if i = j then r • (1 : M₂) else 0 := by
  ext b d
  by_cases h : i = j <;> simp [block, Matrix.one_apply, Prod.mk.injEq, h]

private lemma reduction_mul_self {X : TwoQubits} {r s : ℂ}
    (hX : X * X = r ^ 2 • (1 : TwoQubits)) (hS : partialTraceRight X = (2 * s) • pauliZ) :
    (2 * s) • (block X 0 0 - block X 1 1) = (4 * s ^ 2) • (1 : M₂) ∧
      reduction X * reduction X =
        r ^ 2 • (1 : TwoQubits) - (2 * s) • (pauliZ ⊗ₖ partialTraceLeft X) := by
  let A := block X 0 0
  let B := block X 0 1
  let E := block X 1 0
  let D := block X 1 1
  have trace_system (i j : Qubit) : (block X i j).trace = partialTraceRight X i j := by
    rfl
  have hA : A.trace = 2 * s := by
    simp [A, trace_system, hS, pauliZ]
  have hD : D.trace = -(2 * s) := by
    simp [D, trace_system, hS, pauliZ]
  have hB : B.trace = 0 := by
    simp [B, trace_system, hS, pauliZ]
  have hE : E.trace = 0 := by
    simp [E, trace_system, hS, pauliZ]
  have htop : A * A + B * E = r ^ 2 • (1 : M₂) := by
    simpa [block_mul, block_scalar, A, B, E, D] using congrArg (fun Y => block Y 0 0) hX
  have hbot : E * B + D * D = r ^ 2 • (1 : M₂) := by
    simpa [block_mul, block_scalar, A, B, E, D] using congrArg (fun Y => block Y 1 1) hX
  have hAdiag : A 1 1 = 2 * s - A 0 0 := by
    have h := hA
    simp [Matrix.trace, Fin.sum_univ_two] at h
    linear_combination h
  have hDdiag : D 1 1 = -(2 * s) - D 0 0 := by
    have h := hD
    simp [Matrix.trace, Fin.sum_univ_two] at h
    linear_combination h
  have hBdiag : B 1 1 = -B 0 0 := by
    have h := hB
    simp [Matrix.trace, Fin.sum_univ_two] at h
    linear_combination h
  have hEdiag : E 1 1 = -E 0 0 := by
    have h := hE
    simp [Matrix.trace, Fin.sum_univ_two] at h
    linear_combination h
  have hz : (2 * s) • (A - D) = (4 * s ^ 2) • (1 : M₂) := by
    have eqsum (i j : Qubit) := congrArg (fun N : M₂ => N i j) (congrArg₂ (· + ·) htop hbot)
    have h00 := eqsum 0 0
    have h01 := eqsum 0 1
    have h10 := eqsum 1 0
    have h11 := eqsum 1 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, hAdiag, hDdiag, hBdiag, hEdiag]
        at h00 h01 h10 h11 ⊢
    · linear_combination (h00 - h11) / 2
    · exact mul_eq_zero.mp (show (2 * s) * (A 0 1 - D 0 1) = 0 by linear_combination h01)
        |>.imp_left (fun h => (mul_eq_zero.mp h).resolve_left (by norm_num))
    · exact mul_eq_zero.mp (show (2 * s) * (A 1 0 - D 1 0) = 0 by linear_combination h10)
        |>.imp_left (fun h => (mul_eq_zero.mp h).resolve_left (by norm_num))
    · linear_combination (h11 - h00) / 2
  have hc : partialTraceLeft X = A + D := by
    ext i j
    simp [partialTraceLeft, A, D, block, Fin.sum_univ_two]
  have diag_top : block (reduction X) 0 0 = (2 * s) • (1 : M₂) - A := by
    ext i j
    simp [reduction, hS, pauliZ, block, A]
  have diag_bot : block (reduction X) 1 1 = -(2 * s) • (1 : M₂) - D := by
    ext i j
    simp [reduction, hS, pauliZ, block, D]
  have off_top : block (reduction X) 0 1 = -B := by
    ext i j
    simp [reduction, hS, pauliZ, block, B]
  have off_bot : block (reduction X) 1 0 = -E := by
    ext i j
    simp [reduction, hS, pauliZ, block, E]
  have block_rhs (i j : Qubit) : block (pauliZ ⊗ₖ partialTraceLeft X) i j = (pauliZ i j) • partialTraceLeft X := by rfl
  have cross_top : A * B + B * D = 0 := by
    simpa [block_mul, block_scalar, A, B, D] using congrArg (fun N => block N 0 1) hX
  have cross_bot : E * A + D * E = 0 := by
    simpa [block_mul, block_scalar, A, E, D] using congrArg (fun N => block N 1 0) hX
  have close (i j : Qubit) :
      block (reduction X * reduction X) i j =
        block (r ^ 2 • (1 : TwoQubits) - (2 * s) • (pauliZ ⊗ₖ partialTraceLeft X)) i j := by
    have sub_block (L R : TwoQubits) : block (L - (2 * s) • R) i j =
        block L i j - (2 * s) • block R i j := by rfl
    rw [block_mul, sub_block, block_scalar, block_rhs, hc]
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ, diag_top, diag_bot, off_top, off_bot, smul_smul,
        sub_mul, mul_sub, smul_add, smul_sub]
    · linear_combination (norm := module) htop - hz
    · linear_combination (norm := module) cross_top
    · linear_combination (norm := module) cross_bot
    · linear_combination (norm := module) hbot - hz
  refine ⟨hz, ?_⟩
  ext ⟨i, b⟩ ⟨j, d⟩
  exact congrArg (fun N : M₂ => N b d) (close i j)

private theorem opposite_pairs {a b c d : ℝ} (h₁ : a + b + c + d = 0)
    (h₃ : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 0) :
    (b = -a ∧ d = -c) ∨ (c = -a ∧ d = -b) ∨ (d = -a ∧ c = -b) := by
  have hd : d = -(a + b + c) := by linarith
  rw [hd] at h₃
  have hfactor : (a + b) * (a + c) * (b + c) = 0 := by
    linear_combination h₃ / (-3 : ℝ)
  subst d
  rcases mul_eq_zero.mp hfactor with hab_ac | hbc
  · rcases mul_eq_zero.mp hab_ac with hab | hac
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

private def centeredBath (ρ : TwoQubits) : M₂ := (2 : ℂ) • partialTraceLeft ρ - 1

/-- The Bloch radius of the actual bath marginal of a two-qubit state. -/
def bathBlochRadius (ρ : TwoQubits) : ℝ :=
  let Y := centeredBath ρ
  Real.sqrt ((Y 0 0).re ^ 2 + Complex.normSq (Y 0 1))

private def centered (ρ : TwoQubits) : TwoQubits := (4 : ℂ) • ρ - 1

private lemma centered_thermal (r : ℝ) (P : TwoQubits) :
    centered (thermalSpectrumState r P) = (r : ℂ) • ((2 : ℂ) • P - 1) := by
  simp only [centered, thermalSpectrumState, smul_add, smul_sub, smul_smul]
  module

private lemma thermal_hermitian {P : TwoQubits} (hP : IsRankTwoProjection P) (r : ℝ) :
    (thermalSpectrumState r P).IsHermitian := by
  unfold thermalSpectrumState
  apply IsHermitian.add <;> apply IsHermitian.smul
  · exact isHermitian_one
  · simp [IsSelfAdjoint]
  · exact hP.1
  · simp [IsSelfAdjoint]

private lemma centered_sq {P : TwoQubits} (hP : IsRankTwoProjection P) (r : ℝ) :
    centered (thermalSpectrumState r P) * centered (thermalSpectrumState r P) =
      (r : ℂ) ^ 2 • (1 : TwoQubits) := by
  rw [centered_thermal]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, hP.2.1,
    mul_one, one_mul, smul_sub]
  module

private lemma centered_trace {P : TwoQubits} (hP : IsRankTwoProjection P) (r : ℝ) :
    (centered (thermalSpectrumState r P)).trace = 0 := by
  rw [centered_thermal]
  norm_num [trace_smul, trace_sub, hP.2.2, Fintype.card_prod]

private lemma centered_system {ρ : TwoQubits} {s : ℝ}
    (hs : partialTraceRight ρ = biasedQubit s) :
    partialTraceRight (centered ρ) = (2 * (s : ℂ)) • pauliZ := by
  have entry (i j : Qubit) := congrFun (congrFun hs i) j
  ext i j
  have hij := entry i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialTraceRight, centered, biasedQubit, pauliZ, Fin.sum_univ_two,
      Matrix.one_apply, Prod.mk.injEq] at hij ⊢ <;> linear_combination 4 * hij

private lemma centered_bath (ρ : TwoQubits) :
    partialTraceLeft (centered ρ) = (2 : ℂ) • centeredBath ρ := by
  ext i j
  by_cases h : i = j <;>
    simp [partialTraceLeft, centered, centeredBath, Fin.sum_univ_two,
      Prod.mk.injEq, h] <;> ring

private lemma trace_centeredBath {ρ : TwoQubits} (hρ : (centered ρ).trace = 0) :
    (centeredBath ρ).trace = 0 := by
  rw [← trace_partialTraceLeft, centered_bath, trace_smul, smul_eq_mul] at hρ
  exact (mul_eq_zero.mp hρ).resolve_left (by norm_num)

private lemma centeredBath_hermitian {ρ : TwoQubits} (hρ : ρ.IsHermitian) :
    (centeredBath ρ).IsHermitian := by
  have hb : (partialTraceLeft ρ).IsHermitian := by
    ext i j
    simp [partialTraceLeft, Fin.sum_univ_two, conjTranspose_apply, hρ.apply]
  exact (hb.smul (by simp [IsSelfAdjoint])).sub isHermitian_one

private lemma centeredBath_sq {ρ : TwoQubits} (ht : (centeredBath ρ).trace = 0)
    (hY : (centeredBath ρ).IsHermitian) :
    centeredBath ρ * centeredBath ρ = (bathBlochRadius ρ : ℂ) ^ 2 • (1 : M₂) := by
  let Y := centeredBath ρ
  have hy : Y 1 1 = -Y 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two] at ht
    linear_combination ht
  have hc : Y 1 0 = star (Y 0 1) := (hY.apply 1 0).symm
  have hr : ((Y 0 0).re : ℂ) = Y 0 0 := by
    exact Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hY.apply 0 0)
  have hs : (bathBlochRadius ρ : ℂ) ^ 2 = Y 0 0 ^ 2 + (Complex.normSq (Y 0 1) : ℂ) := by
    rw [← Complex.ofReal_pow, bathBlochRadius, Real.sq_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))]
    push_cast
    rw [show centeredBath ρ = Y from rfl, hr]
  change Y * Y = _
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hy, hc, Complex.star_def,
      Complex.mul_conj, mul_comm (starRingEnd ℂ (Y 0 1))] <;> ring

private def pauliY : M₂ := !![0, -Complex.I; Complex.I, 0]

private lemma pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_transpose (A : M₂) :
    pauliY * Aᵀ * pauliY = A.trace • (1 : M₂) - A := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliY, Matrix.trace, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.transpose_apply]
    <;> rw [show ∀ z : ℂ, Complex.I * z * Complex.I = -z by
      intro z
      calc
        _ = z * (Complex.I * Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring]
    <;> simp

private lemma partialTranspose_reduction (X : TwoQubits) :
    let U := (1 : M₂) ⊗ₖ pauliY
    U * partialTranspose X * U = reduction X := by
  dsimp
  ext ⟨i, b⟩ ⟨j, d⟩
  have h := congrFun (congrFun (pauliY_transpose (block X i j)) b) d
  simpa [block, reduction, partialTranspose, partialTraceRight, Matrix.mul_apply,
    Matrix.trace, Fintype.sum_prod_type, Matrix.one_apply] using h

private lemma trace_conjugate_pow {U A : TwoQubits} (hU : U * U = 1) (n : ℕ) :
    ((U * A * U) ^ n).trace = (A ^ n).trace := by
  have hp : (U * A * U) ^ n = U * A ^ n * U := by
    induction n with
    | zero => simpa using hU.symm
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      calc
        _ = U * A ^ n * (U * U) * A * U := by simp only [mul_assoc]
        _ = _ := by simp [hU, mul_assoc]
  rw [hp, trace_mul_comm, ← mul_assoc, hU, one_mul]

private lemma pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private lemma trace_reduction_mul_tensor {X : TwoQubits} {s : ℂ} {Y : M₂}
    (hs : partialTraceRight X = (2 * s) • pauliZ)
    (hd : (2 * s) • (block X 0 0 - block X 1 1) = (4 * s ^ 2) • (1 : M₂))
    (ht : Y.trace = 0) :
    (2 * s) * (reduction X * (pauliZ ⊗ₖ Y)).trace = 0 := by
  have htensor : (X * (pauliZ ⊗ₖ Y)).trace =
      ((block X 0 0 - block X 1 1) * Y).trace := by
    simp [Matrix.trace, block, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Fintype.sum_prod_type, Matrix.diagonal_apply]
    ring
  rw [reduction, hs, smul_kronecker, sub_mul, smul_mul_assoc, ← mul_kronecker_mul, pauliZ_mul_self,
    one_mul, trace_sub, trace_smul, trace_kronecker, ht, mul_zero, smul_zero, zero_sub,
    htensor, mul_neg, ← smul_eq_mul, ← trace_smul, ← smul_mul_assoc, hd,
    smul_mul_assoc, one_mul, trace_smul, ht, smul_zero, neg_zero]

private lemma reduction_moments {ρ : TwoQubits} {r s : ℝ}
    (hρ : ρ.IsHermitian)
    (hx : centered ρ * centered ρ = (r : ℂ) ^ 2 • (1 : TwoQubits))
    (ht : (centered ρ).trace = 0) (hs : partialTraceRight ρ = biasedQubit s) :
    let K := reduction (centered ρ)
    K.trace = 0 ∧ (K ^ 2).trace = 4 * (r : ℂ) ^ 2 ∧ (K ^ 3).trace = 0 ∧
      (K ^ 4).trace = 4 * ((r : ℂ) ^ 4 + (4 * (s : ℂ) * bathBlochRadius ρ) ^ 2) := by
  dsimp
  let X := centered ρ
  let K := reduction X
  let Y := centeredBath ρ
  let W := pauliZ ⊗ₖ Y
  have hY : Y.trace = 0 := trace_centeredBath ht
  have hZ : pauliZ.trace = 0 := by norm_num [pauliZ, trace_diagonal, Fin.sum_univ_two]
  have hW : W.trace = 0 := by simp [W, trace_kronecker, hY]
  have hWsq : W * W = (bathBlochRadius ρ : ℂ) ^ 2 • (1 : TwoQubits) := by
    dsimp [W, Y]
    rw [← mul_kronecker_mul, pauliZ_mul_self, centeredBath_sq hY (centeredBath_hermitian hρ),
      kronecker_smul, one_kronecker_one]
  have hS := centered_system hs
  obtain ⟨hd, hsq⟩ := reduction_mul_self hx hS
  have hK : K.trace = 0 := by
    simp [K, reduction, X, hS, trace_sub, trace_kronecker, trace_smul, hZ, ht]
  have hKsq : K * K = (r : ℂ) ^ 2 • (1 : TwoQubits) - (4 * (s : ℂ)) • W := by
    rw [show K * K = reduction X * reduction X from rfl, hsq, centered_bath,
      kronecker_smul, smul_smul]
    rw [show (2 * (s : ℂ)) * 2 = 4 * (s : ℂ) by ring]
  -- The scaled difference of the diagonal blocks pairs to zero with the traceless bath matrix.
  have hKW : (4 * (s : ℂ)) * (K * W).trace = 0 := by
    linear_combination 2 * (trace_reduction_mul_tensor hS hd hY)
  change K.trace = 0 ∧ (K ^ 2).trace = _ ∧ (K ^ 3).trace = 0 ∧ (K ^ 4).trace = _
  refine ⟨hK, ?_, ?_, ?_⟩
  · rw [pow_two, hKsq]
    norm_num [trace_sub, trace_smul, hW, Fintype.card_prod]
    ring
  · rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, pow_two, hKsq]
    simp [mul_sub, trace_sub, trace_smul, hK, hKW]
  · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two, pow_two, hKsq]
    simp [sub_mul, mul_sub, smul_smul, trace_sub, trace_smul,
      hW, hWsq, Fintype.card_prod]
    ring

private lemma sign_pair (u c : ℝ) (h : u ^ 2 = c) :
    ({u, -u} : Multiset ℝ) = {Real.sqrt c, -Real.sqrt c} := by
  have hc : 0 ≤ c := h ▸ sq_nonneg u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (Real.sq_sqrt hc).symm) with hu | hu
  · simp [hu]
  · rw [hu, neg_neg]
    exact Multiset.cons_swap _ _ _

private lemma spectrum_of_moments {a b c d R D : ℝ}
    (h₁ : a + b + c + d = 0)
    (h₂ : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * R)
    (h₃ : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 0)
    (h₄ : a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 = 4 * (R ^ 2 + D ^ 2)) :
    ({a, b, c, d} : Multiset ℝ) =
      {Real.sqrt (R + D), -Real.sqrt (R + D), Real.sqrt (R - D), -Real.sqrt (R - D)} := by
  have paired (u v : ℝ) (h₂ : u ^ 2 + v ^ 2 = 2 * R)
      (h₄ : u ^ 4 + v ^ 4 = 2 * (R ^ 2 + D ^ 2)) :
      ({u, -u} : Multiset ℝ) + {v, -v} =
        {Real.sqrt (R + D), -Real.sqrt (R + D), Real.sqrt (R - D), -Real.sqrt (R - D)} := by
    have he : (u ^ 2 - R) ^ 2 = D ^ 2 := by
      linear_combination h₄ / 2 + (u ^ 2 - v ^ 2 - 2 * R) * h₂ / 2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · have hu : u ^ 2 = R + D := by linarith
      have hv : v ^ 2 = R - D := by linarith
      rw [sign_pair _ _ hu, sign_pair _ _ hv]
      rfl
    · have hu : u ^ 2 = R - D := by linarith
      have hv : v ^ 2 = R + D := by linarith
      rw [sign_pair _ _ hu, sign_pair _ _ hv, add_comm]
      rfl
  rcases opposite_pairs h₁ h₃ with ⟨hb, hd⟩ | ⟨hc, hd⟩ | ⟨hd, hc⟩
  · subst b d
    exact paired a c (by nlinarith) (by nlinarith)
  · subst c d
    change a ::ₘ b ::ₘ (-a) ::ₘ ({-b} : Multiset ℝ) = _
    rw [Multiset.cons_swap b (-a)]
    exact paired a b (by nlinarith) (by nlinarith)
  · subst d c
    change a ::ₘ b ::ₘ (-b) ::ₘ (-a) ::ₘ (0 : Multiset ℝ) = _
    rw [Multiset.cons_swap (-b) (-a), Multiset.cons_swap b (-a)]
    exact paired a b (by nlinarith) (by nlinarith)

private lemma partialTranspose_hermitian {ρ : TwoQubits} (hρ : ρ.IsHermitian) :
    (partialTranspose ρ).IsHermitian := by
  ext ⟨i, b⟩ ⟨j, d⟩
  exact hρ.apply (i, d) (j, b)

private lemma centered_partialTranspose (ρ : TwoQubits) :
    centered (partialTranspose ρ) = partialTranspose (centered ρ) := by
  ext ⟨i, b⟩ ⟨j, d⟩
  by_cases h : i = j <;> by_cases hb : b = d <;>
    simp [centered, partialTranspose, Prod.mk.injEq, h, hb, Ne.symm]

private lemma trace_centered_pow {T : TwoQubits} (hT : T.IsHermitian) (n : ℕ) :
    (centered T ^ n).trace =
      ∑ i : Fin 4, ((4 * hT.eigenvalues₀ i - 1 : ℝ) : ℂ) ^ n := by
  let U := Unitary.conjStarAlgAut ℂ TwoQubits hT.eigenvectorUnitary
  have h : centered T =
      U (diagonal (fun i => ((4 * hT.eigenvalues i - 1 : ℝ) : ℂ))) := by
    have hd : diagonal (fun i => ((4 * hT.eigenvalues i - 1 : ℝ) : ℂ)) =
        (4 : ℂ) • diagonal (Complex.ofReal ∘ hT.eigenvalues) - 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hd, map_sub, map_smul, map_one]
    exact congrArg centered hT.spectral_theorem
  rw [h, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  unfold IsHermitian.eigenvalues
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun i => ((4 * hT.eigenvalues₀ i - 1 : ℝ) : ℂ) ^ n))

/-- The four partial-transpose eigenvalues on the doubled thermal orbit, counted with multiplicity. -/
theorem partialTranspose_spectrum {r s : ℝ} {P : TwoQubits}
    (hP : IsRankTwoProjection P)
    (hs : partialTraceRight (thermalSpectrumState r P) = biasedQubit s) :
    let ρ := thermalSpectrumState r P
    let b := bathBlochRadius ρ
    let p := Real.sqrt (r ^ 2 + 4 * s * b)
    let q := Real.sqrt (r ^ 2 - 4 * s * b)
    eigenvalues (partialTranspose ρ) = {(1 + p) / 4, (1 - p) / 4, (1 + q) / 4, (1 - q) / 4} := by
  dsimp
  let ρ := thermalSpectrumState r P
  let b := bathBlochRadius ρ
  let T := partialTranspose ρ
  have hρ := thermal_hermitian hP r
  have hT : T.IsHermitian := partialTranspose_hermitian hρ
  let U := (1 : M₂) ⊗ₖ pauliY
  have hU : U * U = 1 := by
    dsimp [U]
    rw [← mul_kronecker_mul, one_mul, pauliY_mul_self, one_kronecker_one]
  let K := reduction (centered ρ)
  have hK : U * centered T * U = K := by
    rw [show centered T = partialTranspose (centered ρ) from centered_partialTranspose ρ]
    exact partialTranspose_reduction _
  obtain ⟨h₁, h₂, h₃, h₄⟩ := reduction_moments hρ (centered_sq hP r) (centered_trace hP r) hs
  let e (i : Fin 4) := 4 * hT.eigenvalues₀ i - 1
  have htrace (n : ℕ) : (∑ i : Fin 4, e i ^ n) = (K ^ n).trace.re := by
    rw [← hK, trace_conjugate_pow hU, trace_centered_pow hT]
    simp only [e, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  have m₁ := htrace 1
  have m₂ := htrace 2
  have m₃ := htrace 3
  have m₄ := htrace 4
  rw [pow_one, h₁, Complex.zero_re] at m₁
  rw [h₂] at m₂
  rw [h₃, Complex.zero_re] at m₃
  rw [h₄] at m₄
  have hr₂ : (4 * (r : ℂ) ^ 2).re = 4 * r ^ 2 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] using
      Complex.ofReal_re (4 * r ^ (2 : ℕ))
  have hr₄ : (4 * ((r : ℂ) ^ 4 + (4 * (s : ℂ) * b) ^ 2)).re =
      4 * ((r ^ 2) ^ 2 + (4 * s * b) ^ 2) := by
    rw [show (r : ℂ) ^ (4 : ℕ) = ((r : ℂ) ^ 2) ^ 2 by ring]
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
      using Complex.ofReal_re (4 * ((r ^ (2 : ℕ)) ^ (2 : ℕ) + (4 * s * b) ^ (2 : ℕ)))
  rw [hr₂] at m₂
  rw [hr₄] at m₄
  have hsum (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
    conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change f 0 + (f 1 + (f 2 + f 3)) = _
    ring
  rw [hsum] at m₁ m₂ m₃ m₄
  have hspect := spectrum_of_moments (a := e 0) (b := e 1) (c := e 2) (d := e 3)
    (R := r ^ 2) (D := 4 * s * b)
    (by linarith only [m₁]) (by linarith only [m₂])
    (by linarith only [m₃]) (by linarith only [m₄])
  change eigenvalues T = _
  have hmap := congrArg (Multiset.map (fun x : ℝ => (1 + x) / 4)) hspect
  have hinv (i : Fin 4) : (1 + e i) / 4 = hT.eigenvalues₀ i := by dsimp [e]; ring
  rw [eigenvalues, dite_eq_left hT]
  rw [show hT.eigenvalues = hT.eigenvalues₀ ∘ (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map]
  change hT.eigenvalues₀ 0 ::ₘ hT.eigenvalues₀ 1 ::ₘ hT.eigenvalues₀ 2 ::ₘ
    ({hT.eigenvalues₀ 3} : Multiset ℝ) = _
  change Multiset.map (fun x : ℝ => (1 + x) / 4)
      (e 0 ::ₘ e 1 ::ₘ e 2 ::ₘ ({e 3} : Multiset ℝ)) =
    Multiset.map (fun x : ℝ => (1 + x) / 4)
      (Real.sqrt (r ^ 2 + 4 * s * b) ::ₘ (-Real.sqrt (r ^ 2 + 4 * s * b)) ::ₘ
        Real.sqrt (r ^ 2 - 4 * s * b) ::ₘ ({-Real.sqrt (r ^ 2 - 4 * s * b)} : Multiset ℝ)) at hmap
  simp only [Multiset.map_cons, Multiset.map_singleton, hinv, ← sub_eq_add_neg] at hmap
  exact hmap

private lemma traceNorm_spectrum {T : TwoQubits} (hT : T.IsHermitian) :
    traceNorm T = ((eigenvalues T).map abs).sum := by
  unfold traceNorm
  rw [← Matrix.star_eq_conjTranspose, ← CFC.abs, CFC.abs_eq_cfc_norm T hT,
    Matrix.IsHermitian.cfc_eq hT, Matrix.IsHermitian.cfc]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [eigenvalues, hT, Multiset.map_map, Function.comp_def, Real.norm_eq_abs]

/-- On the physical orbit, the negativity is the negative part of the least eigenvalue. -/
theorem negativity_eq {r s : ℝ} {P : TwoQubits} (hP : IsRankTwoProjection P)
    (hs₀ : 0 ≤ s) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hs : partialTraceRight (thermalSpectrumState r P) = biasedQubit s) :
    let ρ := thermalSpectrumState r P
    negativity ρ = max 0 (Real.sqrt (r ^ 2 + 4 * s * bathBlochRadius ρ) - 1) / 4 := by
  dsimp
  let ρ := thermalSpectrumState r P
  let b := bathBlochRadius ρ
  let p := Real.sqrt (r ^ 2 + 4 * s * b)
  let q := Real.sqrt (r ^ 2 - 4 * s * b)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hspec := partialTranspose_spectrum hP hs
  have hq₁ : q ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hsb : 0 ≤ 4 * s * b := mul_nonneg (mul_nonneg (by norm_num) hs₀) hb
    nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hr₁)]
  change (traceNorm (partialTranspose ρ) - 1) / 2 = max 0 (p - 1) / 4
  rw [traceNorm_spectrum (partialTranspose_hermitian (thermal_hermitian hP r)), hspec]
  change ((Multiset.map abs ((1 + p) / 4 ::ₘ (1 - p) / 4 ::ₘ (1 + q) / 4 ::ₘ
      ({(1 - q) / 4} : Multiset ℝ))).sum - 1) / 2 = _
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  change (|(1 + p) / 4| + (|(1 - p) / 4| + (|(1 + q) / 4| + |(1 - q) / 4|)) - 1) / 2 = _
  rw [abs_of_nonneg (by linarith : 0 ≤ (1 + p) / 4),
    abs_of_nonneg (by linarith : 0 ≤ (1 + q) / 4),
    abs_of_nonneg (by linarith : 0 ≤ (1 - q) / 4)]
  by_cases h : p ≤ 1
  · rw [abs_of_nonneg (by linarith : 0 ≤ (1 - p) / 4), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith [lt_of_not_ge h] : (1 - p) / 4 ≤ 0),
      max_eq_right (by linarith [lt_of_not_ge h])]
    ring

private def bathUnitary (V : unitary M₂) : unitary TwoQubits :=
  ⟨(1 : M₂) ⊗ₖ V.val, Matrix.kronecker_mem_unitary (1 : unitary M₂).property V.property⟩

private lemma bathUnitary_system (V : unitary M₂) (ρ : TwoQubits) :
    partialTraceRight (conjStarAlgAut ℂ _ (bathUnitary V) ρ) = partialTraceRight ρ := by
  simpa [conjStarAlgAut_apply, bathUnitary, star_eq_conjTranspose] using
    partialTrace_isometries (1 : M₂) V.val (coe_star_mul_self V) ρ

private lemma bathUnitary_bath (V : unitary M₂) (ρ : TwoQubits) :
    partialTraceLeft (conjStarAlgAut ℂ _ (bathUnitary V) ρ) =
      conjStarAlgAut ℂ _ V (partialTraceLeft ρ) := by
  let e := Equiv.prodComm Qubit Qubit
  let K : TwoQubits := (1 : M₂) ⊗ₖ V.val
  have hK : K.submatrix e e = V.val ⊗ₖ (1 : M₂) := by
    ext i j
    change (1 : M₂) i.2 j.2 * V.val i.1 j.1 = V.val i.1 j.1 * (1 : M₂) i.2 j.2
    exact mul_comm _ _
  change partialTraceRight ((K * ρ * Kᴴ).submatrix e e) =
    V.val * partialTraceRight (ρ.submatrix e e) * V.valᴴ
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
    ← Matrix.conjTranspose_submatrix, hK]
  exact partialTrace_isometries V.val (1 : M₂) (by simp) _

private lemma centeredBath_conjugate (V : unitary M₂) (ρ : TwoQubits) :
    centeredBath (conjStarAlgAut ℂ _ (bathUnitary V) ρ) =
      conjStarAlgAut ℂ _ V (centeredBath ρ) := by
  rw [centeredBath, centeredBath, bathUnitary_bath, map_sub, map_smul, map_one]

private lemma centeredBath_of_bias {ρ : TwoQubits} {b : ℝ}
    (h : partialTraceLeft ρ = biasedQubit b) : centeredBath ρ = (b : ℂ) • pauliZ := by
  rw [centeredBath, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [biasedQubit, pauliZ, Matrix.one_apply] <;> ring

private lemma heat_centeredBath (Δ r : ℝ) (ρ : TwoQubits) :
    bathHeat Δ r ρ = Δ * (r + (centeredBath ρ 1 1).re) / 2 := by
  norm_num [bathHeat, centeredBath, Matrix.one_apply, Complex.mul_re]
  ring

private lemma centeredBath_aligned {ρ : TwoQubits} (hρ : ρ.IsHermitian)
    (htrace : (centered ρ).trace = 0) :
    ∃ V : unitary M₂, ∃ y : ℝ, |y| = bathBlochRadius ρ ∧
      centeredBath (conjStarAlgAut ℂ _ (bathUnitary V) ρ) = (y : ℂ) • pauliZ := by
  let Y := centeredBath ρ
  have hY : Y.IsHermitian := centeredBath_hermitian hρ
  have ht : Y.trace = 0 := trace_centeredBath htrace
  let V := star hY.eigenvectorUnitary
  let F := conjStarAlgAut ℂ M₂ V
  have hd : F Y = diagonal (Complex.ofReal ∘ hY.eigenvalues) :=
    hY.conjStarAlgAut_star_eigenvectorUnitary
  have hsum : hY.eigenvalues 0 + hY.eigenvalues 1 = 0 := by
    have ht' : (F Y).trace = 0 := by
      rw [show F Y = V.val * Y * star V.val from rfl,
        trace_mul_cycle, coe_star_mul_self, one_mul, ht]
    rw [hd, trace_diagonal, Fin.sum_univ_two] at ht'
    simpa [Function.comp_def] using congrArg Complex.re ht'
  have hsq := congrArg F (centeredBath_sq ht hY)
  change F (Y * Y) = _ at hsq
  rw [map_mul, hd, diagonal_mul_diagonal, map_smul, map_one] at hsq
  have hy : hY.eigenvalues 0 ^ 2 = bathBlochRadius ρ ^ 2 := by
    simpa [Function.comp_def, Complex.mul_re, pow_two] using
      congrArg (fun M : M₂ => (M 0 0).re) hsq
  have hb : 0 ≤ bathBlochRadius ρ := Real.sqrt_nonneg _
  refine ⟨V, hY.eigenvalues 0, ?_, ?_⟩
  · exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp hy).trans (abs_of_nonneg hb)
  · rw [centeredBath_conjugate, show conjStarAlgAut ℂ _ V (centeredBath ρ) = F Y from rfl, hd]
    have hneg : hY.eigenvalues 1 = -hY.eigenvalues 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ, hneg]

private lemma bath_rotation {b t : ℝ} (hb : 0 < b) (ht : |t| ≤ b) :
    ∃ V : unitary M₂, ∃ z : ℝ, t ^ 2 + z ^ 2 = b ^ 2 ∧
      conjStarAlgAut ℂ _ V ((b : ℂ) • pauliZ) = !![(t : ℂ), (z : ℂ); (z : ℂ), -(t : ℂ)] := by
  let w := (b + t) / (2 * b)
  let c := Real.sqrt w
  let d := Real.sqrt (1 - w)
  let z := 2 * b * d * c
  have hd : 0 < 2 * b := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  have hw₀ : 0 ≤ w := div_nonneg (by linarith) hd.le
  have hw₁ : w ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hc₂ : c ^ 2 = w := Real.sq_sqrt hw₀
  have hd₂ : d ^ 2 = 1 - w := Real.sq_sqrt (sub_nonneg.mpr hw₁)
  let M : M₂ := !![(c : ℂ), -(d : ℂ); (d : ℂ), (c : ℂ)]
  have hsum : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by
    exact_mod_cast (show c ^ 2 + d ^ 2 = 1 by rw [hc₂, hd₂]; ring)
  have hM : Mᴴ * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]
    · linear_combination hsum
    · ring
    · ring
    · linear_combination hsum
  refine ⟨⟨M, Matrix.mem_unitaryGroup_iff'.2 hM⟩, z, ?_, ?_⟩
  · simp only [z, mul_pow, hc₂, hd₂]
    dsimp [w]
    field_simp
    ring
  · have hdiff : (b : ℂ) * (c : ℂ) ^ 2 - (b : ℂ) * (d : ℂ) ^ 2 = t := by
      exact_mod_cast (show b * c ^ 2 - b * d ^ 2 = t by
        rw [hc₂, hd₂]
        dsimp [w]
        field_simp
        ring)
    change M * ((b : ℂ) • pauliZ) * Mᴴ = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, z, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_two]
    · linear_combination hdiff
    · ring
    · ring
    · linear_combination -hdiff

/-- At fixed heat and system bias, the bath Bloch radii on the unitary orbit fill the
closed interval from the absolute heat bias to the compatibility bound. -/
theorem bathBlochRadius_heat_iff {r s Δ Q b : ℝ} (hs₀ : 0 ≤ s) (hsr : s ≤ r)
    (hΔ : 0 < Δ) :
    (∃ ρ : TwoQubits, (∃ U : unitary TwoQubits, conjStarAlgAut ℂ _ U (supportedInput r) = ρ) ∧
      partialTraceRight ρ = biasedQubit s ∧ bathHeat Δ r ρ = Q ∧ bathBlochRadius ρ = b) ↔
    b ∈ Set.Icc |r - 2 * Q / Δ| (r - s) := by
  have hr₀ := hs₀.trans hsr
  let t := r - 2 * Q / Δ
  have ht : Δ * t = Δ * r - 2 * Q := by dsimp [t]; field_simp
  constructor
  · rintro ⟨ρ, ⟨U, hU⟩, hS, hQ, rfl⟩
    obtain ⟨P, hP, rfl⟩ := (supported_unitary_orbit_iff r ρ).1 ⟨U, hU⟩
    let ρ := thermalSpectrumState r P
    have htrace := centered_trace hP r
    have hdiag : (centeredBath ρ 1 1).re = -t := by
      have h := (heat_centeredBath Δ r ρ).symm.trans hQ
      apply (mul_right_inj' hΔ.ne').1
      linarith
    refine ⟨?_, ?_⟩
    · change |t| ≤ bathBlochRadius ρ
      have hsum := congrArg Complex.re (trace_centeredBath htrace)
      simp [Matrix.trace, Fin.sum_univ_two] at hsum
      have h00 : (centeredBath ρ 0 0).re = t := by linarith
      rw [bathBlochRadius, h00, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Complex.normSq_nonneg _))
    · obtain ⟨V, y, hy, hY⟩ := centeredBath_aligned (thermal_hermitian hP r) htrace
      let ρ' := conjStarAlgAut ℂ _ (bathUnitary V) ρ
      have hU' : conjStarAlgAut ℂ _ (bathUnitary V * U) (supportedInput r) = ρ' := by
        rw [conjStarAlgAut_mul_apply, hU]
      obtain ⟨hlo, hhi⟩ := (unitary_heat_iff hr₀ hΔ (bathHeat Δ r ρ')).1
        ⟨bathUnitary V * U, by rw [hU', bathUnitary_system, hS], hU' ▸ rfl⟩
      have hheat : bathHeat Δ r ρ' = Δ * (r - y) / 2 := by
        rw [heat_centeredBath, hY]
        simp [pauliZ, sub_eq_add_neg]
      rw [hheat, abs_of_nonneg hs₀] at hlo hhi
      rw [← hy, abs_le]
      constructor
      · apply (mul_le_mul_iff_right₀ hΔ).1
        linarith
      · apply (mul_le_mul_iff_right₀ hΔ).1
        linarith
  · intro hb
    have htb : |t| ≤ b := hb.1
    have hb₀ : 0 ≤ b := (abs_nonneg t).trans htb
    have hcompat : |s| + |b| ≤ r := by
      rw [abs_of_nonneg hs₀, abs_of_nonneg hb₀]
      linarith [hb.2]
    obtain ⟨P, hP, hS, hB⟩ := signed_bias_witness hr₀ hcompat
    let ρ := thermalSpectrumState r P
    obtain ⟨U, hU⟩ := (supported_unitary_orbit_iff r ρ).2 ⟨P, hP, rfl⟩
    have hY : centeredBath ρ = (b : ℂ) • pauliZ := centeredBath_of_bias hB
    by_cases hbzero : b = 0
    · have htzero : t = 0 := abs_eq_zero.mp (le_antisymm (htb.trans_eq hbzero) (abs_nonneg t))
      refine ⟨ρ, ⟨U, hU⟩, hS, ?_, ?_⟩
      · rw [heat_centeredBath, hY, hbzero]
        simp at ht ⊢
        rw [htzero, mul_zero] at ht
        linarith
      · simp [bathBlochRadius, hY, hbzero]
    · obtain ⟨V, z, hz, hV⟩ := bath_rotation (lt_of_le_of_ne hb₀ (Ne.symm hbzero)) htb
      let ρ' := conjStarAlgAut ℂ _ (bathUnitary V) ρ
      have hY' : centeredBath ρ' = !![(t : ℂ), (z : ℂ); (z : ℂ), -(t : ℂ)] := by
        rw [centeredBath_conjugate, hY, hV]
      refine ⟨ρ', ⟨bathUnitary V * U, by rw [conjStarAlgAut_mul_apply, hU]⟩,
        (bathUnitary_system V ρ).trans hS, ?_, ?_⟩
      · rw [heat_centeredBath, hY']
        simp
        linarith
      · rw [bathBlochRadius, hY']
        simp [Complex.normSq_ofReal, ← pow_two, hz, Real.sqrt_sq hb₀]

private lemma negativity_image_Icc {r s lo hi : ℝ} (hs : 0 ≤ s) (hends : lo ≤ hi) :
    let f := fun b : ℝ => max 0 (Real.sqrt (r ^ 2 + 4 * s * b) - 1) / 4
    f '' Set.Icc lo hi = Set.Icc (f lo) (f hi) := by
  dsimp
  apply ContinuousOn.image_Icc_of_monotoneOn hends
  · fun_prop
  · intro a _ b _ hab
    exact div_le_div_of_nonneg_right
      (max_le_max_left _ (sub_le_sub_right (Real.sqrt_le_sqrt (by gcongr)) _)) (by norm_num)

/-- At each feasible heat, every negativity between the values at the two radius endpoints is
attained on the physical orbit with the prescribed system marginal. -/
theorem negativity_heat_range {r s Δ Q : ℝ} (hs₀ : 0 ≤ s) (hsr : s ≤ r) (hr₁ : r ≤ 1)
    (hΔ : 0 < Δ) (hlo : Δ * s / 2 ≤ Q) (hhi : Q ≤ Δ * (r - s / 2)) :
    let f := fun b : ℝ => max 0 (Real.sqrt (r ^ 2 + 4 * s * b) - 1) / 4
    {n : ℝ | ∃ ρ : TwoQubits, (∃ U : unitary TwoQubits, conjStarAlgAut ℂ _ U (supportedInput r) = ρ) ∧
      partialTraceRight ρ = biasedQubit s ∧ bathHeat Δ r ρ = Q ∧ negativity ρ = n} =
    Set.Icc (f |r - 2 * Q / Δ|) (f (r - s)) := by
  dsimp
  let f := fun b : ℝ => max 0 (Real.sqrt (r ^ 2 + 4 * s * b) - 1) / 4
  have hr₀ := hs₀.trans hsr
  have hends : |r - 2 * Q / Δ| ≤ r - s := by
    have hfeasible : Δ * |s| / 2 ≤ Q ∧ Q ≤ Δ * (r - |s| / 2) := by
      rw [abs_of_nonneg hs₀]
      exact ⟨hlo, hhi⟩
    obtain ⟨U, hS, hQ⟩ := (unitary_heat_iff hr₀ hΔ Q).2 hfeasible
    let ρ := conjStarAlgAut ℂ _ U (supportedInput r)
    have hb := (bathBlochRadius_heat_iff hs₀ hsr hΔ).1 ⟨ρ, ⟨U, rfl⟩, hS, hQ, rfl⟩
    exact hb.1.trans hb.2
  have hneg {ρ : TwoQubits} (hU : ∃ U : unitary TwoQubits,
      conjStarAlgAut ℂ _ U (supportedInput r) = ρ) (hS : partialTraceRight ρ = biasedQubit s) :
      negativity ρ = f (bathBlochRadius ρ) := by
    obtain ⟨P, hP, rfl⟩ := (supported_unitary_orbit_iff r ρ).1 hU
    exact negativity_eq hP hs₀ hr₀ hr₁ hS
  change _ = Set.Icc (f |r - 2 * Q / Δ|) (f (r - s))
  rw [← negativity_image_Icc hs₀ hends]
  ext n
  constructor
  · rintro ⟨ρ, hU, hS, hQ, hn⟩
    exact ⟨bathBlochRadius ρ, (bathBlochRadius_heat_iff hs₀ hsr hΔ).1 ⟨ρ, hU, hS, hQ, rfl⟩,
      (hneg hU hS).symm.trans hn⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨ρ, hU, hS, hQ, hB⟩ := (bathBlochRadius_heat_iff hs₀ hsr hΔ).2 hb
    exact ⟨ρ, hU, hS, hQ, (hneg hU hS).trans (congrArg f hB)⟩

end QubitBathPartialTransposeSpectrum
