/- GID: D5/S3/Quantum/BlockNorm/OptimizedPhaseSquare
   generality: G
   mirror-B: D5/B/S3/Quantum/BlockNorm/OptimizedPhaseSquare
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Full complex-phase positivity bounds the evaluated weighted square and its second harmonic. -/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NoncommRing

/-! # Optimized evaluation of the weighted phase square -/

set_option autoImplicit false

open Matrix
open scoped Matrix ComplexOrder

namespace D5.S3.Quantum.BlockNorm.OptimizedPhaseSquare

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem positiveBlockDiag (P Q : Matrix n n ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (fromBlocks P 0 0 Q).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hP.isHermitian.fromBlocks (by simp) hQ.isHermitian) ?_
  intro x
  have hp := add_nonneg (hP.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  convert hp using 1
  simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_def]

private theorem oneQuadrature (D E H : Matrix n n ℂ)
    (hE : E.PosDef) (hDE : (E - D).PosSemidef) (hH : H.IsHermitian)
    (hplus : (D + H).PosSemidef) (hminus : (D - H).PosSemidef) :
    (D - H * E⁻¹ * H).PosSemidef := by
  let T : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 1 1 (-1)
  have hs := (positiveBlockDiag _ _ hplus hminus).conjTranspose_mul_mul_same T
  have hadd : D + H + (D - H) = D + D := by abel
  have hsub : D + H + (H - D) = H + H := by abel
  have htwo : (fromBlocks (D + D) (H + H) (H + H) (D + D)).PosSemidef := by
    simpa [T, fromBlocks_conjTranspose, fromBlocks_multiply, hadd, hsub] using hs
  have hhalf := htwo.smul (α := ℝ) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  have hhalf_add (M : Matrix n n ℂ) : (1 / 2 : ℝ) • (M + M) = M := by
    rw [← two_smul ℝ M, smul_smul]
    norm_num
  have hd : (fromBlocks D H H D).PosSemidef := by
    simpa only [fromBlocks_smul, hhalf_add] using hhalf
  have hsum := hd.add (positiveBlockDiag (E - D) 0 hDE PosSemidef.zero)
  have hb : (fromBlocks E H H D).PosSemidef := by
    have hsumE : D + (E - D) = E := by abel
    simpa [fromBlocks_add, hsumE] using hsum
  let := hE.isUnit.invertible
  have hb' : (fromBlocks E H Hᴴ D).PosSemidef := by simpa only [hH.eq] using hb
  simpa only [hH.eq] using (PosDef.fromBlocks₁₁ H D hE).mp hb'

/-- A phase and its opposite give a weighted square bound for the Hermitian dilation. -/
private theorem phase_square_defect (K L : Matrix n n ℂ) (z : ℂ) (hK : K.PosDef)
    (hplus : (K + (z • L + star z • Lᴴ)).PosSemidef)
    (hminus : (K - (z • L + star z • Lᴴ)).PosSemidef) :
    (K - (z • L + star z • Lᴴ) * K⁻¹ * (z • L + star z • Lᴴ)).PosSemidef := by
  have hQ : (z • L + star z • Lᴴ).IsHermitian := by
    change (z • L + star z • Lᴴ)ᴴ = _
    simp [Matrix.conjTranspose_smul, add_comm]
  exact oneQuadrature K K _ hK (by simpa using (PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef))
    hQ hplus hminus

open scoped ComplexConjugate

private theorem phase_extract_norm (c : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (z^2 * c).re = ‖c‖ := by
  by_cases hc : c = 0
  · subst c
    exact ⟨1, by simp, by simp⟩
  have hnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (conj c / (‖c‖ : ℂ)) zero_lt_two
  have hunit : ‖z‖ = 1 := by
    have h := congrArg norm hz
    rw [norm_pow, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg c), div_self hnorm] at h
    nlinarith [norm_nonneg z]
  refine ⟨z,hunit,?_⟩
  rw [hz, div_mul_eq_mul_div, mul_comm (conj c) c, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re, pow_two,
    mul_div_cancel_right₀ _ hnorm]

private def evaluate (A : Matrix n n ℂ) (x : n → ℂ) : ℂ :=
  star x ⬝ᵥ A *ᵥ x

omit [DecidableEq n] in
private theorem evaluate_adjoint (A : Matrix n n ℂ) (x : n → ℂ) :
    evaluate Aᴴ x = star (evaluate A x) := by
  unfold evaluate
  calc
    star x ⬝ᵥ Aᴴ *ᵥ x = star (star (Aᴴ *ᵥ x) ⬝ᵥ x) := star_dotProduct _ _
    _ = star (star x ⬝ᵥ A *ᵥ x) := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

omit [DecidableEq n] in
private theorem evaluate_sub (A B : Matrix n n ℂ) (x : n → ℂ) :
    evaluate (A - B) x = evaluate A x - evaluate B x := by
  simp [evaluate, sub_mulVec, dotProduct_sub]

omit [DecidableEq n] in
private theorem evaluate_add (A B : Matrix n n ℂ) (x : n → ℂ) :
    evaluate (A + B) x = evaluate A x + evaluate B x := by
  simp [evaluate, add_mulVec, dotProduct_add]

omit [DecidableEq n] in
private theorem evaluate_smul (a : ℂ) (A : Matrix n n ℂ) (x : n → ℂ) :
    evaluate (a • A) x = a * evaluate A x := by
  simp [evaluate, smul_mulVec, dotProduct_smul]

/-- Positive Hermitian dilations at all unit phases bound the phase-independent
energy together with twice the modulus of the second harmonic. -/
theorem evaluated_phase_square_bound (K L : Matrix n n ℂ) (x : n → ℂ)
    (hK : K.PosDef)
    (hcap : ∀ z : ℂ, ‖z‖ = 1 → (K + (z • L + star z • Lᴴ)).PosSemidef) :
    (star x ⬝ᵥ (L * K⁻¹ * Lᴴ + Lᴴ * K⁻¹ * L) *ᵥ x).re +
      2 * ‖star x ⬝ᵥ (L * K⁻¹ * L) *ᵥ x‖ ≤ (star x ⬝ᵥ K *ᵥ x).re := by
  change (evaluate (L * K⁻¹ * Lᴴ + Lᴴ * K⁻¹ * L) x).re +
    2 * ‖evaluate (L * K⁻¹ * L) x‖ ≤ (evaluate K x).re
  let C := L * K⁻¹ * L
  let B := L * K⁻¹ * Lᴴ + Lᴴ * K⁻¹ * L
  obtain ⟨z,hunit,hangle⟩ := phase_extract_norm (evaluate C x)
  have hb : (K - (z • L + star z • Lᴴ)).PosSemidef := by
    simpa [star_neg, neg_smul, sub_eq_add_neg, neg_add_rev, add_comm (- (z • L))] using
      hcap (-z) (by simpa using hunit)
  have hzprod : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
    norm_num
  have hzprod' : star z * z = 1 := by rw [mul_comm, hzprod]
  have hC : Cᴴ = Lᴴ * K⁻¹ * Lᴴ := by
    simp only [C, conjTranspose_mul, hK.isHermitian.inv.eq]
    noncomm_ring
  have heq : (z • L + star z • Lᴴ) * K⁻¹ * (z • L + star z • Lᴴ) =
      B + (z ^ 2) • C + (star (z ^ 2)) • Cᴴ := by
    simp only [C,hC,B,pow_two,star_mul,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hzprod,hzprod',one_smul]
    noncomm_ring
  have hp := (phase_square_defect K L z hK (hcap z hunit) hb).dotProduct_mulVec_nonneg x
  change 0 ≤ evaluate _ x at hp
  rw [heq, evaluate_sub, evaluate_add, evaluate_add, evaluate_smul, evaluate_smul,
    evaluate_adjoint, ← star_mul] at hp
  have hn := (Complex.nonneg_iff.mp hp).1
  have hangle' : (evaluate C x * z ^ 2).re = ‖evaluate C x‖ := by
    rw [mul_comm]
    exact hangle
  simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    hangle, hangle'] at hn
  dsimp [B,C] at *
  linarith

end D5.S3.Quantum.BlockNorm.OptimizedPhaseSquare
