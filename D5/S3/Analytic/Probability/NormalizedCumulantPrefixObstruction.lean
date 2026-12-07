/- GID: D5/S3/Analytic/Probability/NormalizedCumulantPrefixObstruction
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/NormalizedCumulantPrefixObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sixth-order obstruction to pairwise inverse estimates for normalized cumulants. -/
module

public import D5.S3.Analytic.Probability.NormalizedCumulantInjectivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A sixth-order obstruction for normalized cumulants

The real polynomial map admits prefix collisions in every neighborhood, with
positive sixth discrepancy and failure of every inverse exponent above one sixth.
Positive-variance mixture realizations and statistical rates are separate claims.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace D5.S3.Analytic.Probability.NormalizedCumulantPrefixObstruction

open D5.S3.Analytic.Probability.NormalizedCumulantInjectivity

/-- In every neighborhood of the origin, the first three observations collide at
different separations while the sixth discrepancy violates every proposed
pairwise Hölder estimate with exponent greater than one sixth. All coordinates
and the nonzero asymmetry parameter are arbitrary real numbers. -/
theorem prefix_sixth_order_obstruction (a : ℝ) (ha : a ≠ 0)
    (rho : ℝ) (hrho : 0 < rho) (alpha : ℝ) (halpha : (1 / 6 : ℝ) < alpha)
    (C : ℝ) (hC : 0 < C) :
    ∃ d e delta gamma : ℝ,
      |d| < rho ∧ |e| < rho ∧ |delta| < rho ∧ |gamma| < rho ∧ d ≠ e ∧
      C3 a d delta = C3 a e gamma ∧
      C4 a d delta = C4 a e gamma ∧
      C5 a d delta = C5 a e gamma ∧
      0 < |C6 a d delta - C6 a e gamma| ∧
      C * Real.rpow |C6 a d delta - C6 a e gamma| alpha < |d - e| := by
  simp only [Real.rpow_eq_pow]
  obtain ⟨d0, e0, delta0, gamma0, hgap, h3, h4, h5⟩ := prefix_collision a ha
  have h6 : C6 a d0 delta0 ≠ C6 a e0 gamma0 := by
    intro heq
    have hp : Phi a (d0, delta0) = Phi a (e0, gamma0) := by
      exact Prod.ext h3 (Prod.ext h4 (Prod.ext h5 heq))
    have hd : d0 = e0 := congrArg Prod.fst ((phi_injective_iff a).mpr ha hp)
    rw [hd, sub_self] at hgap
    norm_num at hgap
  let kappa := |C6 a d0 delta0 - C6 a e0 gamma0|
  have hkappa : 0 < kappa := abs_pos.mpr (sub_ne_zero.mpr h6)
  let beta := 6 * alpha - 1
  have hbeta : 0 < beta := by dsimp [beta]; linarith only [halpha]
  let M := 1 + |d0| + |e0| + |delta0| + |gamma0|
  have hM : 0 < M := by dsimp [M]; positivity
  have hdM : |d0| ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg e0, abs_nonneg delta0, abs_nonneg gamma0]
  have heM : |e0| ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg d0, abs_nonneg delta0, abs_nonneg gamma0]
  have hdeltaM : |delta0| ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg d0, abs_nonneg e0, abs_nonneg gamma0]
  have hgammaM : |gamma0| ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg d0, abs_nonneg e0, abs_nonneg delta0]
  let b := (C * kappa ^ alpha)⁻¹
  have hb : 0 < b := inv_pos.mpr (mul_pos hC (Real.rpow_pos_of_pos hkappa alpha))
  let t := min (1 / 2 : ℝ) (min (rho / (2 * M)) (b ^ beta⁻¹))
  have ht : 0 < t := lt_min (by norm_num)
    (lt_min (div_pos hrho (by positivity)) (Real.rpow_pos_of_pos hb _))
  have htHalf : t ≤ 1 / 2 := min_le_left _ _
  have htRho : t ≤ rho / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have htPower : t ≤ b ^ beta⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have htM : t * M ≤ rho / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp htRho
    nlinarith only [hh]
  have htSq : t ^ 2 ≤ t := by nlinarith only [ht, htHalf]
  have hsmall (x : ℝ) (hx : |x| ≤ M) : |t * x| < rho := by
    rw [abs_mul, abs_of_pos ht]
    have hh := mul_le_mul_of_nonneg_left hx ht.le
    linarith only [hh, htM, hrho]
  have hsmallSq (x : ℝ) (hx : |x| ≤ M) : |t ^ 2 * x| < rho := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    have hh := mul_le_mul_of_nonneg_right htSq (abs_nonneg x)
    have hh' := mul_le_mul_of_nonneg_left hx ht.le
    linarith only [hh, hh', htM, hrho]
  have hscaledGap : |t * d0 - t * e0| = 2 * t := by
    calc
      |t * d0 - t * e0| = |t * (d0 - e0)| := by congr 1; ring
      _ = 2 * t := by rw [hgap, abs_mul, abs_of_pos ht]; norm_num <;> ring
  have hscaledSixth :
      |C6 a (t * d0) (t ^ 2 * delta0) - C6 a (t * e0) (t ^ 2 * gamma0)| =
        t ^ 6 * kappa := by
    rw [c6_scale, c6_scale, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 6)]
  have hpower : t ^ beta ≤ b := by
    have hh := Real.rpow_le_rpow ht.le htPower hbeta.le
    rwa [Real.rpow_inv_rpow hb.le (ne_of_gt hbeta)] at hh
  have hbound : C * kappa ^ alpha * t ^ beta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hpower
      (mul_pos hC (Real.rpow_pos_of_pos hkappa alpha)).le
    have hid : C * kappa ^ alpha * b = 1 := by
      exact mul_inv_cancel₀ (ne_of_gt (mul_pos hC (Real.rpow_pos_of_pos hkappa alpha)))
    rwa [hid] at hh
  have hrealPower : (t ^ 6) ^ alpha = t * t ^ beta := by
    rw [← Real.rpow_natCast_mul ht.le 6 alpha]
    norm_num only [Nat.cast_ofNat]
    have hexp : (6 : ℝ) * alpha = 1 + beta := by dsimp [beta]; ring
    rw [hexp, Real.rpow_add ht, Real.rpow_one]
  refine ⟨t * d0, t * e0, t ^ 2 * delta0, t ^ 2 * gamma0,
    hsmall d0 hdM, hsmall e0 heM, hsmallSq delta0 hdeltaM,
    hsmallSq gamma0 hgammaM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hz : |t * d0 - t * e0| = 0 := by rw [heq, sub_self, abs_zero]
    rw [hscaledGap] at hz
    linarith only [ht, hz]
  · rw [c3_scale, c3_scale, h3]
  · rw [c4_scale, c4_scale, h4]
  · rw [c5_scale, c5_scale, h5]
  · rw [hscaledSixth]
    exact mul_pos (pow_pos ht 6) hkappa
  · rw [hscaledSixth, hscaledGap, Real.mul_rpow (by positivity : 0 ≤ t ^ 6) hkappa.le,
      hrealPower]
    have hh := mul_le_mul_of_nonneg_left hbound ht.le
    calc
      C * (t * t ^ beta * kappa ^ alpha) =
          t * (C * kappa ^ alpha * t ^ beta) := by ring
      _ ≤ t := by simpa only [mul_one] using hh
      _ < 2 * t := by linarith only [ht]


end D5.S3.Analytic.Probability.NormalizedCumulantPrefixObstruction

end
