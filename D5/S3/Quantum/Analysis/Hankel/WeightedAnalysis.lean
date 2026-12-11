/- GID: D5/S3/Quantum/Analysis/Hankel/WeightedAnalysis
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weighted analysis, block exchange and exact operator factorization. -/

import D5.S3.Quantum.Analysis.Hankel.ExponentialSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-! The exact factorization through two coefficient coordinates per rate. -/

section

open InnerProductSpace Real
open scoped InnerProductSpace lp ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

abbrev Block := WithLp 2 (ℂ × ℂ)
abbrev CoefficientSpace := ℓ²(ℕ, Block)

def weightedExp (q : ℕ) : H :=
  (sqrt (rate q))⁻¹ • expVector (rate_pos q)

def weightedLinearExp (q : ℕ) : H :=
  sqrt (rate q) • linearExpVector (rate_pos q)

private theorem weightedExp_norm_sq (q : ℕ) : ‖weightedExp q‖ ^ 2 = 1 / (2 * rate q ^ 2) := by
  rw [weightedExp, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    sq_sqrt (rate_pos q).le, expVector_norm_sq]
  field_simp [(rate_pos q).ne']

private theorem weightedLinearExp_norm_sq (q : ℕ) :
    ‖weightedLinearExp q‖ ^ 2 = 1 / (4 * rate q ^ 2) := by
  rw [weightedLinearExp, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), mul_pow,
    sq_sqrt (rate_pos q).le, linearExpVector_norm_sq]
  field_simp [(rate_pos q).ne']

def blockCoefficients (u : H) (q : ℕ) : Block :=
  WithLp.toLp 2 (⟪weightedExp q, u⟫_ℂ, ⟪weightedLinearExp q, u⟫_ℂ)

private theorem inner_norm_sq_le (x u : H) :
    ‖⟪x, u⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x u) _

private theorem blockCoefficients_norm_bound (u : H) (q : ℕ) :
    ‖blockCoefficients u q‖ ^ 2 ≤ (3 / (4 * rate q ^ 2)) * ‖u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖⟪weightedExp q, u⟫_ℂ‖ ^ 2 + ‖⟪weightedLinearExp q, u⟫_ℂ‖ ^ 2 ≤ _
  calc
    _ ≤ ‖weightedExp q‖ ^ 2 * ‖u‖ ^ 2 + ‖weightedLinearExp q‖ ^ 2 * ‖u‖ ^ 2 :=
      add_le_add (inner_norm_sq_le _ _) (inner_norm_sq_le _ _)
    _ = _ := by
      rw [weightedExp_norm_sq, weightedLinearExp_norm_sq]
      field_simp [(rate_pos q).ne']
      ring

private def blockBound (q : ℕ) : ℝ := 3 / (4 * rate q ^ 2)

private theorem summable_blockBound : Summable blockBound := by
  have base := summable_hankel_tail_trace_majorant 0 le_rfl
  have scaled := base.mul_left (3 * sqrt 2 / 4)
  have sqPos : 0 < sqrt (2 : ℝ) := by positivity
  refine scaled.congr ?_
  intro q
  unfold blockBound rate
  simp only [mul_zero, zero_mul, neg_zero, exp_zero, zero_div, zero_add, one_mul]
  field_simp [sqPos.ne']

theorem weightedVectors_norm_sq_summable :
    Summable (fun q => ‖weightedExp q‖ ^ 2 + ‖weightedLinearExp q‖ ^ 2) := by
  refine summable_blockBound.congr fun q => ?_
  rw [weightedExp_norm_sq, weightedLinearExp_norm_sq]
  unfold blockBound
  field_simp [(rate_pos q).ne']
  ring

private theorem blockCoefficients_summable (u : H) :
    Summable (fun q : ℕ => ‖blockCoefficients u q‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (blockCoefficients_norm_bound u)
    (summable_blockBound.mul_right (‖u‖ ^ 2))

private def analysisLinear : H →ₗ[ℂ] CoefficientSpace where
  toFun u := ⟨blockCoefficients u, memℓp_gen (by
    simpa [Real.rpow_natCast] using blockCoefficients_summable u)⟩
  map_add' u v := by
    ext q
    change blockCoefficients (u + v) q = blockCoefficients u q + blockCoefficients v q
    simp only [blockCoefficients, inner_add_right]
    rfl
  map_smul' c u := by
    ext q
    change blockCoefficients (c • u) q = c • blockCoefficients u q
    simp only [blockCoefficients, inner_smul_right]
    rfl

def weightedAnalysis : H →L[ℂ] CoefficientSpace :=
  analysisLinear.mkContinuous (sqrt (∑' q, blockBound q)) fun u => by
    have hnonneg : 0 ≤ ∑' q, blockBound q := tsum_nonneg (fun q => by
      unfold blockBound; positivity)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, sq_sqrt hnonneg]
    have hnorm : ‖analysisLinear u‖ ^ 2 = ∑' q, ‖blockCoefficients u q‖ ^ 2 := by
      change ‖analysisLinear u‖ ^ 2 = ∑' q, ‖(analysisLinear u) q‖ ^ 2
      simpa only [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (analysisLinear u)
    rw [hnorm]
    rw [← summable_blockBound.tsum_mul_right]
    exact (blockCoefficients_summable u).tsum_le_tsum (blockCoefficients_norm_bound u)
      (summable_blockBound.mul_right _)

@[simp] theorem weightedAnalysis_apply (u : H) (q : ℕ) :
    weightedAnalysis u q = blockCoefficients u q := rfl

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real Complex
open scoped ComplexConjugate

namespace D5.S3.Quantum.Analysis.Hankel

noncomputable def shiftBlock (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (↑(Real.exp (-t)) * (↑t * z.1 + z.2), ↑(Real.exp (-t)) * z.1)

def blockForm (z w : ℂ × ℂ) : ℝ :=
  (conj z.1 * w.1 + conj z.2 * w.2).re

private theorem shiftBlock_injective (t : ℝ) : Function.Injective (shiftBlock t) := by
  intro z w h
  have scale : (↑(Real.exp (-t)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos (-t)).ne'
  have x := mul_left_cancel₀ scale (congrArg Prod.snd h)
  have sum := mul_left_cancel₀ scale (congrArg Prod.fst h)
  change z.1 = w.1 at x
  change (t : ℂ) * z.1 + z.2 = (t : ℂ) * w.1 + w.2 at sum
  rw [x] at sum
  exact Prod.ext x (add_left_cancel sum)

theorem shiftBlock_both_signs (t : ℝ) (ht : 0 ≤ t) :
    ∃ pos neg : ℂ × ℂ,
      0 < blockForm pos (shiftBlock t pos) ∧ blockForm neg (shiftBlock t neg) < 0 := by
  refine ⟨(1, 1), (1, (-(t + 1) : ℝ)), ?_, ?_⟩
  · have v : blockForm (1,1) (shiftBlock t (1,1)) = Real.exp (-t) * (t + 2) := by
      simp [blockForm, shiftBlock, Complex.mul_re, Complex.add_re]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
      ring
    rw [v]
    apply mul_pos (Real.exp_pos _)
    linarith
  · have v :
        blockForm (1, (-(t + 1) : ℝ)) (shiftBlock t (1, (-(t + 1) : ℝ))) =
          Real.exp (-t) * (-(t + 2)) := by
      simp [blockForm, shiftBlock, Complex.mul_re, Complex.add_re]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
      ring
    rw [v]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    linarith

end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace Real
open scoped InnerProductSpace lp ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private def middleBlock (t : ℝ) (z : Block) : Block :=
  WithLp.toLp 2 (shiftBlock t (WithLp.ofLp z))

private theorem middleBlock_norm_le (t : ℝ) (ht : 0 ≤ t) (z : Block) :
    ‖middleBlock t z‖ ≤ ‖z‖ := by
  let diag : Block := WithLp.toLp 2 (z.fst, 0)
  let swap : Block := WithLp.toLp 2 (z.snd, z.fst)
  have hdiag : ‖diag‖ = ‖z.fst‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    change sqrt (‖z.fst‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) = _
    simp
  have hswap : ‖swap‖ = ‖z‖ := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    change sqrt (‖z.snd‖ ^ 2 + ‖z.fst‖ ^ 2) = _
    rw [add_comm]
  have heq : middleBlock t z = (↑(exp (-t)) : ℂ) • ((↑t : ℂ) • diag + swap) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [middleBlock, shiftBlock, diag, swap, smul_eq_mul, mul_add]
  have hscale : exp (-t) * (t + 1) ≤ 1 := by
    rw [exp_neg, inv_mul_eq_div]
    exact (div_le_one (exp_pos _)).2 (by linarith [add_one_le_exp t])
  rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ exp (-t) * (‖(↑t : ℂ) • diag‖ + ‖swap‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le
    _ ≤ exp (-t) * (t * ‖z‖ + ‖z‖) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, hdiag, hswap]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le ℂ z) ht) le_rfl) (exp_pos _).le
    _ = (exp (-t) * (t + 1)) * ‖z‖ := by ring
    _ ≤ ‖z‖ := by simpa using mul_le_mul_of_nonneg_right hscale (norm_nonneg z)

private def middleLinear (R : ℝ) (hR : 0 ≤ R) : CoefficientSpace →ₗ[ℂ] CoefficientSpace where
  toFun z := ⟨fun q => middleBlock (2 * R * rate q) (z q),
    (lp.memℓp z).mono' (fun q => middleBlock_norm_le _ (by positivity [rate_pos q]) _)⟩
  map_add' z w := by
    ext q
    change middleBlock _ (z q + w q) = middleBlock _ (z q) + middleBlock _ (w q)
    apply WithLp.ofLp_injective 2
    ext <;> simp [middleBlock, shiftBlock, mul_add, add_add_add_comm]
  map_smul' c z := by
    ext q
    change middleBlock _ (c • z q) = c • middleBlock _ (z q)
    apply WithLp.ofLp_injective 2
    ext <;> simp [middleBlock, shiftBlock, smul_eq_mul] <;> ring

def middleOperator (R : ℝ) (hR : 0 ≤ R) : CoefficientSpace →L[ℂ] CoefficientSpace :=
  (middleLinear R hR).mkContinuous 1 fun z => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num)
    intro q
    exact middleBlock_norm_le _ (by positivity [rate_pos q]) _

@[simp] theorem middleOperator_apply (R : ℝ) (hR : 0 ≤ R) (z : CoefficientSpace) (q : ℕ) :
    WithLp.ofLp (middleOperator R hR z q) =
      shiftBlock (2 * R * rate q) (WithLp.ofLp (z q)) := rfl

theorem middleOperator_injective (R : ℝ) (hR : 0 ≤ R) :
    Function.Injective (middleOperator R hR) := by
  intro z w h
  ext q
  have hc := congrArg (fun x : CoefficientSpace => WithLp.ofLp (x q)) h
  change shiftBlock _ (WithLp.ofLp (z q)) = shiftBlock _ (WithLp.ofLp (w q)) at hc
  exact WithLp.ofLp_injective 2 (shiftBlock_injective _ hc)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace Real ContinuousLinearMap
open scoped InnerProductSpace lp ComplexConjugate

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem real_smul_inner (r : ℝ) (x y : H) :
    ⟪r • x, y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, Complex.real_smul]

private theorem block_inner_eq_summand (R : ℝ) (hR : 0 ≤ R) (u v : H) (q : ℕ) :
    ⟪weightedAnalysis u q, middleOperator R hR (weightedAnalysis v) q⟫_ℂ =
      ⟪u, shiftSummand R (rate_pos q) v⟫_ℂ := by
  have hc (x y : ℂ) : ⟪x, y⟫_ℂ = conj x * y := by
    change y * conj x = _
    ring
  simp only [WithLp.prod_inner_apply, middleOperator_apply, weightedAnalysis_apply,
    blockCoefficients, WithLp.ofLp_toLp, weightedExp, weightedLinearExp, real_smul_inner,
    shiftBlock, shiftSummand, smul_apply, add_apply, rankOne_apply, inner_add_right,
    inner_smul_right, hc, map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hs : (↑(sqrt (rate q)) : ℂ) ^ 2 = ↑(rate q) := by
    exact_mod_cast sq_sqrt (rate_pos q).le
  have hn : (↑(sqrt (rate q)) : ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.mpr (rate_pos q)).ne'
  push_cast
  field_simp [hn]
  rw [hs]
  ring

theorem shiftedOperator_eq_weighted_factorization (R : ℝ) (hR : 0 ≤ R) :
    shiftedOperator R =
      (↑(1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) •
        (weightedAnalysis.adjoint.comp ((middleOperator R hR).comp weightedAnalysis)) := by
  ext1 v
  apply ext_inner_left ℂ
  intro u
  simp only [shiftedOperator, smul_apply, inner_smul_right, comp_apply, adjoint_inner_right]
  congr 1
  let evaluation : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)
  change evaluation (∑' q : ℕ, shiftSummand R (rate_pos q)) =
    ⟪weightedAnalysis u, middleOperator R hR (weightedAnalysis v)⟫_ℂ
  rw [evaluation.map_tsum (summable_shiftSummand R hR), lp.inner_eq_tsum]
  exact tsum_congr fun q => (block_inner_eq_summand R hR u v q).symm

end
end D5.S3.Quantum.Analysis.Hankel

end
