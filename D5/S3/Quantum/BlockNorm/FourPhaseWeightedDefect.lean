/- GID: D5/S3/Quantum/BlockNorm/FourPhaseWeightedDefect
   generality: G
   mirror-B: D5/B/S3/Quantum/BlockNorm/FourPhaseWeightedDefect
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Four contractive phases control both weighted cross terms of a matrix pencil. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NoncommRing

/-! # Weighted defect of four contractive phases -/

set_option autoImplicit false

open Matrix
open scoped Matrix ComplexOrder

namespace D5.S3.Quantum.BlockNorm.FourPhaseWeightedDefect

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

private theorem twoQuadratures (D E B : Matrix n n ℂ)
    (hE : E.PosDef) (hDE : (E - D).PosSemidef)
    (h₁ : (D + (B + Bᴴ)).PosSemidef) (h₂ : (D - (B + Bᴴ)).PosSemidef)
    (h₃ : (D + Complex.I • (B - Bᴴ)).PosSemidef)
    (h₄ : (D - Complex.I • (B - Bᴴ)).PosSemidef) :
    (D - (B * E⁻¹ * Bᴴ + Bᴴ * E⁻¹ * B)).PosSemidef := by
  let H := B + Bᴴ
  let J := Complex.I • (B - Bᴴ)
  have hH : H.IsHermitian := by
    change Hᴴ = H
    simp [H, add_comm]
  have hJ : J.IsHermitian := by
    change Jᴴ = J
    simp only [J, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hquad : H * E⁻¹ * H + J * E⁻¹ * J =
      (2 : ℝ) • (B * E⁻¹ * Bᴴ + Bᴴ * E⁻¹ * B) := by
    simp only [H, J, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
      neg_one_smul, two_smul]
    noncomm_ring
  have hs := (oneQuadrature D E H hE hDE hH h₁ h₂).add
    (oneQuadrature D E J hE hDE hJ h₃ h₄)
  have heq : D - H * E⁻¹ * H + (D - J * E⁻¹ * J) =
      (2 : ℝ) • (D - (B * E⁻¹ * Bᴴ + Bᴴ * E⁻¹ * B)) := by
    calc
      _ = D + D - (H * E⁻¹ * H + J * E⁻¹ * J) := by abel
      _ = _ := by rw [hquad, ← two_smul ℝ D, ← smul_sub]
  rw [heq] at hs
  have hhalf := hs.smul (α := ℝ) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hhalf

open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem capDefect (A : Matrix n n ℂ) (hA : ‖A‖ ≤ 1) :
    (1 - Aᴴ * A).PosSemidef := by
  have hpos : 0 ≤ Aᴴ * A := (posSemidef_conjTranspose_mul_self A).nonneg
  have hnorm : ‖Aᴴ * A‖ ≤ 1 := by
    change ‖star A * A‖ ≤ 1
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg A]
  exact Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hpos).mp hnorm))

/-- Four contractive phases give the weighted sum of the forward and reverse cross terms.
The positive definite majorant is the only inverted matrix. -/
theorem weighted_defect_of_four_phases (C W E : Matrix n n ℂ)
    (hE : E.PosDef) (hmajor : (E - (1-Cᴴ*C-Wᴴ*W)).PosSemidef)
    (h₁ : ‖C + W‖ ≤ 1) (h₂ : ‖C - W‖ ≤ 1)
    (h₃ : ‖C + Complex.I • W‖ ≤ 1) (h₄ : ‖C - Complex.I • W‖ ≤ 1) :
    (1-Cᴴ*C-Wᴴ*W - ((Cᴴ*W)*E⁻¹*(Cᴴ*W)ᴴ + (Cᴴ*W)ᴴ*E⁻¹*(Cᴴ*W))).PosSemidef := by
  apply twoQuadratures _ _ _ hE hmajor
  · convert capDefect (C-W) h₂ using 1
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    noncomm_ring
  · convert capDefect (C+W) h₁ using 1
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    noncomm_ring
  · convert capDefect (C-Complex.I • W) h₄ using 1
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      neg_smul, smul_sub, Matrix.conjTranspose_conjTranspose, sub_mul, mul_sub]
    abel
  · convert capDefect (C+Complex.I • W) h₃ using 1
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      neg_smul, smul_sub, Matrix.conjTranspose_conjTranspose, add_mul, mul_add]
    abel

end D5.S3.Quantum.BlockNorm.FourPhaseWeightedDefect
