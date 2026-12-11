/- GID: D5/S3/Quantum/Analysis/Hankel/AdjointInjectivity
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniqueness of the synthesis series and density of the weighted analysis range. -/

import D5.S3.Quantum.Analysis.Hankel.AnalysisInjectivity
import D5.S3.Quantum.Analysis.Hankel.WeightedAnalysis
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Unique synthesis on the half-line and dense range of analysis. -/

section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace lp ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def weightedSynthesisTerm (z : CoefficientSpace) (q : ℕ) : H :=
  (z q).fst • weightedExp q + (z q).snd • weightedLinearExp q

private theorem norm_prod_summable (f g : ℕ → ℝ)
    (hf0 : ∀ q, 0 ≤ f q) (hg0 : ∀ q, 0 ≤ g q)
    (hf : Summable (fun q => f q ^ 2)) (hg : Summable (fun q => g q ^ 2)) :
    Summable (fun q => f q * g q) := by
  have hp : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  apply Real.summable_mul_of_Lp_Lq_of_nonneg hp hf0 hg0
  · simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hf
  · simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hg

private theorem weightedSynthesisTerm_summable_norm (z : CoefficientSpace) :
    Summable (fun q : ℕ => ‖weightedSynthesisTerm z q‖) := by
  have hz : Summable (fun q : ℕ => ‖z q‖ ^ 2) := by
    simpa only [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      using (lp.memℓp z).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hF : Summable (fun q => ‖weightedExp q‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_right (sq_nonneg _)) weightedVectors_norm_sq_summable
  have hG : Summable (fun q => ‖weightedLinearExp q‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) weightedVectors_norm_sq_summable
  have hF' := norm_prod_summable (fun q => ‖z q‖) (fun q => ‖weightedExp q‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hz hF
  have hG' := norm_prod_summable (fun q => ‖z q‖) (fun q => ‖weightedLinearExp q‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hz hG
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hF'.add hG')
  intro q
  unfold weightedSynthesisTerm
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_right (WithLp.norm_fst_le ℂ (z q)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (WithLp.norm_snd_le ℂ (z q)) (norm_nonneg _))

private theorem weightedAnalysis_adjoint_eq_sum (z : CoefficientSpace) :
    weightedAnalysis.adjoint z = ∑' q : ℕ, weightedSynthesisTerm z q := by
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right, lp.inner_eq_tsum]
  change _ = innerSL ℂ u (∑' q : ℕ, weightedSynthesisTerm z q)
  rw [(innerSL ℂ u).map_tsum (weightedSynthesisTerm_summable_norm z).of_norm]
  apply tsum_congr
  intro q
  have hc (x y : ℂ) : ⟪x, y⟫_ℂ = (starRingEnd ℂ) x * y := by
    change y * (starRingEnd ℂ) x = _
    ring
  simp only [weightedAnalysis_apply, blockCoefficients, WithLp.prod_inner_apply,
    hc, inner_conj_symm, innerSL_apply_apply, weightedSynthesisTerm, inner_add_right,
    inner_smul_right]
  change ⟪u, weightedExp q⟫_ℂ * (z q).fst + ⟪u, weightedLinearExp q⟫_ℂ * (z q).snd = _
  ring

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Real Filter InnerProductSpace
open scoped ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def synthesisProfile (z : CoefficientSpace) (q : ℕ) (x : ℝ) : ℂ :=
  ((z q).fst * (↑(sqrt (rate q)) : ℂ)⁻¹ +
    (z q).snd * (sqrt (rate q) : ℂ) * (x : ℂ)) *
    (exp (-(rate q * x)) : ℂ)

private theorem synthesisTerm_profile (z : CoefficientSpace) (q : ℕ) :
    (weightedSynthesisTerm z q : ℝ → ℂ) =ᵐ[μ] synthesisProfile z q := by
  unfold weightedSynthesisTerm weightedExp weightedLinearExp
  filter_upwards [Lp.coeFn_add ((z q).fst • ((sqrt (rate q))⁻¹ • expVector (rate_pos q)))
      ((z q).snd • (sqrt (rate q) • linearExpVector (rate_pos q))),
    Lp.coeFn_smul (z q).fst ((sqrt (rate q))⁻¹ • expVector (rate_pos q)),
    Lp.coeFn_smul (z q).snd (sqrt (rate q) • linearExpVector (rate_pos q)),
    Lp.coeFn_smul (sqrt (rate q))⁻¹ (expVector (rate_pos q)),
    Lp.coeFn_smul (sqrt (rate q)) (linearExpVector (rate_pos q)),
    (expProfile_mem (rate_pos q)).coeFn_toLp (f := expProfile (rate q)),
    (linearExpProfile_mem (rate_pos q)).coeFn_toLp (f := linearExpProfile (rate q))]
      with x h0 h1 h2 h3 h4 h5 h6
  simp only [Pi.add_apply, Pi.smul_apply] at h0 h1 h2 h3 h4
  rw [h0, h1, h2, h3, h4]
  change (z q).fst • ((sqrt (rate q))⁻¹ • ((expProfile_mem (rate_pos q)).toLp _ x)) +
    (z q).snd • (sqrt (rate q) • ((linearExpProfile_mem (rate_pos q)).toLp _ x)) = _
  rw [h5, h6]
  simp only [synthesisProfile, expProfile, linearExpProfile, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv]
  ring

private theorem weightedAnalysis_adjoint_ae_eq_profile (z : CoefficientSpace) :
    (weightedAnalysis.adjoint z : ℝ → ℂ) =ᵐ[μ] fun x => ∑' q, synthesisProfile z q x := by
  rw [weightedAnalysis_adjoint_eq_sum]
  have hn : (∑' q, ‖weightedSynthesisTerm z q‖ₑ) ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (weightedSynthesisTerm_summable_norm z)
  exact (Lp.coeFn_tsum hn).trans ((ae_all_iff.mpr fun q => synthesisTerm_profile z q).mono
    fun _ hx => tsum_congr hx)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real Set
open scoped ENNReal lp

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def constantCoefficient (z : CoefficientSpace) (q : ℕ) : ℂ :=
  (z q).fst * (↑(sqrt (rate q)) : ℂ)⁻¹

def linearCoefficient (z : CoefficientSpace) (q : ℕ) : ℂ :=
  (z q).snd * (sqrt (rate q) : ℂ)

private theorem synthesisProfile_eq (z : CoefficientSpace) (q : ℕ) (x : ℝ) :
    synthesisProfile z q x =
      (constantCoefficient z q + linearCoefficient z q * (x : ℂ)) *
        (exp (-(rate q * x)) : ℂ) := rfl

private theorem constantCoefficient_norm_le (z : CoefficientSpace) (q : ℕ) :
    ‖constantCoefficient z q‖ ≤ 2 * ‖z‖ := by
  have hn : (1 / 2 : ℝ) ≤ sqrt (rate q) := by
    rw [le_sqrt (by norm_num) (rate_pos q).le]
    unfold rate
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hn' : (sqrt (rate q))⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (sqrt_pos.mpr (rate_pos q))).2 (by linarith)
  have block : ‖(z q).fst‖ ≤ ‖z‖ :=
    (WithLp.norm_fst_le ℂ _).trans (lp.norm_apply_le_norm (by norm_num) z q)
  rw [constantCoefficient, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
  simpa only [mul_comm] using mul_le_mul block hn' (by positivity) (norm_nonneg z)

private theorem linearCoefficient_norm_le (z : CoefficientSpace) (q : ℕ) :
    ‖linearCoefficient z q‖ ≤ ((q : ℝ) + 1) * ‖z‖ := by
  have hn : sqrt (rate q) ≤ ((q : ℝ) + 1) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    unfold rate
    nlinarith [sq_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) q]
  have block : ‖(z q).snd‖ ≤ ‖z‖ :=
    (WithLp.norm_snd_le ℂ _).trans (lp.norm_apply_le_norm (by norm_num) z q)
  rw [linearCoefficient, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
  simpa only [mul_comm] using mul_le_mul block hn (sqrt_nonneg _) (norm_nonneg z)

private theorem coefficientPolynomial_norm_le (z : CoefficientSpace) (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖constantCoefficient z q + linearCoefficient z q * (x : ℂ)‖ ≤
      (2 + ((q : ℝ) + 1) * x) * ‖z‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  calc
    _ ≤ 2 * ‖z‖ + (((q : ℝ) + 1) * ‖z‖) * x :=
      add_le_add (constantCoefficient_norm_le z q)
        (mul_le_mul_of_nonneg_right (linearCoefficient_norm_le z q) hx)
    _ = _ := by ring

private theorem summable_affine_exponential (a b ε : ℝ) (hε : 0 < ε) :
    Summable (fun q : ℕ => (a + b * q) * exp (-(ε * q))) := by
  have hratio : ‖exp (-ε)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.mpr (neg_neg_of_pos hε)
  have hgeom := (summable_geometric_of_norm_lt_one hratio).mul_left a
  have hweighted := (summable_pow_mul_geometric_of_norm_lt_one 1 hratio).mul_left b
  refine (hgeom.add hweighted).congr fun q => ?_
  have he : (exp (-ε)) ^ q = exp (-(ε * q)) := by
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [← he]
  simp only [pow_one]
  ring

private theorem synthesisProfile_uniform_bound (z : CoefficientSpace) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ bound : ℕ → ℝ, Summable bound ∧ ∀ q x, x ∈ Icc ε M → ‖synthesisProfile z q x‖ ≤ bound q := by
  let bound (q : ℕ) : ℝ := (2 + M + M * q) * exp (-(ε * q)) * ‖z‖
  refine ⟨bound, (summable_affine_exponential (2 + M) M ε hε).mul_right _, ?_⟩
  intro q x hx
  have hxp : 0 ≤ x := hε.le.trans hx.1
  have hxq : ε * (q : ℝ) ≤ rate q * x := by
    calc
      _ ≤ (q : ℝ) * x := by
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold rate; linarith) hxp
  rw [synthesisProfile_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ ((2 + ((q : ℝ) + 1) * x) * ‖z‖) * exp (-(rate q * x)) :=
      mul_le_mul_of_nonneg_right (coefficientPolynomial_norm_le z q hxp) (exp_pos _).le
    _ ≤ ((2 + ((q : ℝ) + 1) * M) * ‖z‖) * exp (-(ε * q)) := by
      apply mul_le_mul _ (exp_le_exp.mpr (neg_le_neg hxq)) (exp_pos _).le
        (by positivity)
      gcongr
      exact hx.2
    _ = bound q := by unfold bound; ring

private theorem synthesisProfileSum_continuousOn (z : CoefficientSpace) :
    ContinuousOn (fun x => ∑' q, synthesisProfile z q x) (Ioi (0 : ℝ)) := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  have hx' : 0 < x := hx
  obtain ⟨bound, hs, hbound⟩ := synthesisProfile_uniform_bound z
    (show 0 < x / 2 by positivity) (show 0 ≤ x + 1 by positivity)
  have hc : ContinuousOn (fun y => ∑' q, synthesisProfile z q y) (Icc (x / 2) (x + 1)) :=
    continuousOn_tsum (fun q => by
      apply Continuous.continuousOn
      unfold synthesisProfile
      fun_prop) hs hbound
  refine ⟨Ioo (x / 2) (x + 1), isOpen_Ioo, ⟨by linarith, by linarith⟩, hc.mono ?_⟩
  exact fun _ h => ⟨h.2.1.le, h.2.2.le⟩

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real Filter
open scoped Topology

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def normalizedTailTerm (z : CoefficientSpace) (j n : ℕ) (x : ℝ) : ℂ :=
  (constantCoefficient z (n + (j + 1)) + linearCoefficient z (n + (j + 1)) * (x : ℂ)) *
    (exp (-(((n : ℝ) + 1) * x)) : ℂ)

def normalizedTail (z : CoefficientSpace) (j : ℕ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, normalizedTailTerm z j n x

private def tailMajorant (j n : ℕ) : ℝ :=
  ((j : ℝ) + 4 + n) * exp (-(n : ℝ))

private theorem tailMajorant_summable (j : ℕ) : Summable (tailMajorant j) := by
  have h := summable_pow_mul_exp_neg_nat_mul 1 (show (0 : ℝ) < 1 by norm_num)
  simp only [pow_one, neg_mul, one_mul] at h
  refine ((summable_exp_neg_nat.mul_left ((j : ℝ) + 4)).add h).congr ?_
  intro n
  unfold tailMajorant
  ring

private theorem normalizedTailTerm_norm_bound (z : CoefficientSpace) (j n : ℕ) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖normalizedTailTerm z j n x‖ ≤
      (((1 + x) * exp (-x)) * ‖z‖) * tailMajorant j n := by
  have hzero : 0 ≤ x := by linarith
  have hes : exp (-(((n : ℝ) + 1) * x)) ≤ exp (-x) * exp (-(n : ℝ)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  rw [normalizedTailTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ ((2 + (((n + (j + 1) : ℕ) : ℝ) + 1) * x) * ‖z‖) * exp (-(((n : ℝ) + 1) * x)) :=
      mul_le_mul_of_nonneg_right (coefficientPolynomial_norm_le z _ hzero) (exp_pos _).le
    _ ≤ ((((j : ℝ) + 4 + n) * (1 + x)) * ‖z‖) * (exp (-x) * exp (-(n : ℝ))) := by
      apply mul_le_mul _ hes (exp_pos _).le (by positivity)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      push_cast
      linarith [show 0 ≤ (j : ℝ) + n + 2 * x by positivity]
    _ = _ := by unfold tailMajorant; ring

private theorem normalizedTailTerm_summable (z : CoefficientSpace) (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun n => normalizedTailTerm z j n x) :=
  Summable.of_norm_bounded ((tailMajorant_summable j).mul_left _)
    (fun n => normalizedTailTerm_norm_bound z j n hx)

private theorem normalizedTail_tendsto_zero (z : CoefficientSpace) (j : ℕ) :
    Tendsto (normalizedTail z j) atTop (𝓝 0) := by
  let C := ∑' n, tailMajorant j n
  have tend : Tendsto (fun x : ℝ => (1 + x) * exp (-x)) atTop (𝓝 0) := by
    simp_rw [add_mul, one_mul]
    simpa only [zero_add, pow_one] using
      tendsto_exp_neg_atTop_nhds_zero.add (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  have limit : Tendsto (fun x : ℝ => ((1 + x) * exp (-x) * ‖z‖) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tend.mul_const ‖z‖).mul_const C
  apply squeeze_zero_norm' _ limit
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have majorant := (tailMajorant_summable j).mul_left (((1 + x) * exp (-x)) * ‖z‖)
  have h_le := fun n => normalizedTailTerm_norm_bound z j n hx
  have normsum := Summable.of_nonneg_of_le (fun n => norm_nonneg (normalizedTailTerm z j n x))
    h_le majorant
  calc
    _ ≤ ∑' n, ‖normalizedTailTerm z j n x‖ := norm_tsum_le_tsum_norm normsum
    _ ≤ ∑' n, (((1 + x) * exp (-x)) * ‖z‖) * tailMajorant j n :=
      normsum.tsum_le_tsum h_le majorant
    _ = _ := (tailMajorant_summable j).tsum_mul_left _

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real Filter Set Finset
open scoped Topology

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem normalizationTerm (z : CoefficientSpace) (j n : ℕ) (x : ℝ) :
    (exp (rate j * x) : ℂ) * synthesisProfile z (n + (j + 1)) x =
      normalizedTailTerm z j n x := by
  rw [synthesisProfile_eq, normalizedTailTerm, mul_left_comm, ← Complex.ofReal_mul, ← exp_add]
  congr 3
  unfold rate
  push_cast
  ring

private theorem normalizationAt (z : CoefficientSpace) (j : ℕ) (x : ℝ) :
    (exp (rate j * x) : ℂ) * synthesisProfile z j x =
      constantCoefficient z j + linearCoefficient z j * (x : ℂ) := by
  rw [synthesisProfile_eq, mul_left_comm, ← Complex.ofReal_mul, ← exp_add, add_neg_cancel,
    exp_zero, Complex.ofReal_one, mul_one]

private theorem leadingPolynomial_eq_neg_tail
    (z : CoefficientSpace) (j : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (hprev : ∀ q < j, constantCoefficient z q = 0 ∧ linearCoefficient z q = 0)
    (hzero : ∑' q, synthesisProfile z q x = 0) :
    constantCoefficient z j + linearCoefficient z j * (x : ℂ) =
      -normalizedTail z j x := by
  have hx' : 0 < x := by linarith
  obtain ⟨bound, hs, hb⟩ := synthesisProfile_uniform_bound z hx' hx'.le
  have hsum : Summable (fun q => synthesisProfile z q x) :=
    Summable.of_norm_bounded hs (fun q => hb q x ⟨le_rfl, le_rfl⟩)
  let F (q : ℕ) := (exp (rate j * x) : ℂ) * synthesisProfile z q x
  have hsF : Summable F := hsum.mul_left _
  have hzF : (∑' q, F q) = 0 := by
    calc
      _ = (exp (rate j * x) : ℂ) * (∑' q, synthesisProfile z q x) := hsum.tsum_mul_left _
      _ = _ := by rw [hzero, mul_zero]
  have hsplit := hsF.sum_add_tsum_nat_add (j + 1)
  rw [hzF, sum_range_succ] at hsplit
  have hsmall : ∑ q ∈ range j, F q = 0 := by
    apply sum_eq_zero
    intro q hq
    obtain ⟨ha, hb⟩ := hprev q (mem_range.mp hq)
    simp [F, synthesisProfile_eq, ha, hb]
  have hfirst : F j = constantCoefficient z j + linearCoefficient z j * (x : ℂ) :=
    normalizationAt z j x
  have hrest : (∑' n : ℕ, F (n + (j + 1))) = normalizedTail z j x :=
    tsum_congr fun n => normalizationTerm z j n x
  rw [hsmall, zero_add, hfirst, hrest] at hsplit
  exact (eq_neg_iff_add_eq_zero).mpr hsplit

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology lp

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem linearPolynomial_tendsto_zero {a b : ℂ}
    (h : Tendsto (fun x : ℝ => a + b * (x : ℂ)) atTop (𝓝 0)) : a = 0 ∧ b = 0 := by
  have hs : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hd := (h.comp hs).sub h
  have hb : Tendsto (fun _ : ℝ => b) atTop (𝓝 0) := by
    rw [sub_zero] at hd
    refine hd.congr fun x => ?_
    change a + b * (((x + 1 : ℝ) : ℂ)) - (a + b * (x : ℂ)) = b
    push_cast
    ring
  have hb' : b = 0 := tendsto_const_nhds_iff.mp hb
  refine ⟨?_, hb'⟩
  simpa [hb', tendsto_const_nhds_iff] using h

private theorem weightedAnalysis_adjoint_injective : Function.Injective weightedAnalysis.adjoint := by
  apply (injective_iff_map_eq_zero weightedAnalysis.adjoint).2
  intro z hzero
  by_contra hnz
  have H : ∃ q : ℕ, z q ≠ 0 := by
    by_contra! hh
    apply hnz
    ext q
    exact hh q
  let j := Nat.find H
  have hj : z j ≠ 0 := Nat.find_spec H
  have hprev (q : ℕ) (hq : q < j) :
      constantCoefficient z q = 0 ∧ linearCoefficient z q = 0 := by
    have hzq : z q = 0 := by
      by_contra h
      exact (not_le_of_gt hq) (Nat.find_min' H h)
    simp [constantCoefficient, linearCoefficient, hzq]
  have hprofile := weightedAnalysis_adjoint_ae_eq_profile z
  rw [hzero] at hprofile
  have hsum : (fun x => ∑' q, synthesisProfile z q x) =ᵐ[μ] (0 : ℝ → ℂ) :=
    hprofile.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  have heq := Measure.eqOn_open_of_ae_eq hsum isOpen_Ioi
    (synthesisProfileSum_continuousOn z) continuous_const.continuousOn
  have hlim : Tendsto (fun x : ℝ => constantCoefficient z j + linearCoefficient z j * (x : ℂ))
      atTop (𝓝 0) := by
    have hn := (normalizedTail_tendsto_zero z j).neg
    rw [neg_zero] at hn
    refine hn.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (leadingPolynomial_eq_neg_tail z j hx hprev (heq (show 0 < x by linarith))).symm
  obtain ⟨ha, hb⟩ := linearPolynomial_tendsto_zero hlim
  have hn : (↑(Real.sqrt (rate j)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (rate_pos j)).ne'
  have hfst : (z j).fst = 0 := (mul_eq_zero.mp ha).resolve_right (inv_ne_zero hn)
  have hsnd : (z j).snd = 0 := (mul_eq_zero.mp hb).resolve_right hn
  exact hj (WithLp.ofLp_injective 2 (Prod.ext hfst hsnd))

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open ContinuousLinearMap Submodule
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

theorem weightedAnalysis_denseRange : DenseRange weightedAnalysis := by
  rw [denseRange_iff_closure_range]
  change closure (weightedAnalysis.range : Set CoefficientSpace) = Set.univ
  rw [← Submodule.topologicalClosure_coe]
  suffices weightedAnalysis.range.topologicalClosure = ⊤ by rw [this]; rfl
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range]
  exact LinearMap.ker_eq_bot_of_injective weightedAnalysis_adjoint_injective

theorem shiftedOperator_injective (R : ℝ) (hR : 0 ≤ R) :
    Function.Injective (shiftedOperator R) := by
  rw [shiftedOperator_eq_weighted_factorization R hR]
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have hc : (↑(1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < 1 / (4 * Real.pi ^ 2) by positivity).ne'
  change (↑(1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) •
    weightedAnalysis.adjoint (middleOperator R hR (weightedAnalysis x)) = 0 at hx
  have h1 := (smul_eq_zero.mp hx).resolve_left hc
  have h2 : middleOperator R hR (weightedAnalysis x) = 0 :=
    weightedAnalysis_adjoint_injective (h1.trans (map_zero _).symm)
  have h3 : weightedAnalysis x = 0 :=
    middleOperator_injective R hR (h2.trans (map_zero _).symm)
  exact weightedAnalysis_injective (h3.trans (map_zero _).symm)

end
end D5.S3.Quantum.Analysis.Hankel

end
