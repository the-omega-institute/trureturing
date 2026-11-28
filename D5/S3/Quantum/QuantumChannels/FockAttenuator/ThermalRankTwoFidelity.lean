/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalRankTwoFidelity
   generality: I
   mirror-B: none(waiver:external-open-problem-resolution)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank-two thermal-loss bath fidelity strictly beats pure-resource overlap. -/

/-
proof_shape: content
escape_witness: simultaneous signed-moment evaluation and strict absolute-sum gap
admission_basis: escape-witness
Direct source: Gao and Adesso, arXiv:2611.33955v1, discussion §29.1.
The channel translation is recorded in the accompanying Library note. These
Lean declarations prove the scalar coefficient theorem used by that translation.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict rank-two Hellinger improvement for thermal-loss bath coefficients

For `0 < z < t < 1`, the signed products of the two bath amplitudes have a
summable absolute value. Their signed sum has square `1 - s^4`, and the square
of their absolute sum is strictly larger.

For the channel interpretation, the Braunstein–Kimble noise-mode identity gives
the common beamsplitter dilation. The squeezing calculation must identify the
normalized diagonal bath probabilities `p_k` and `q_k` with the squared
amplitudes whose product is `overlapWeight t z k`. This gives the identification
`sqrt (p_k * q_k) = |overlapWeight t z k|`. Fidelity monotonicity under the
shared dilation and test then gives the one-use simulation lower bound.

Source problem https://arxiv.org/html/2611.33955v1#p29.1
-/

namespace ThermalRankTwoFidelity

noncomputable section

/-- The resource's Schmidt ratio in the thermal-loss parametrization. -/
def schmidtRatio (t z : ℝ) : ℝ := (t - z) / (1 - t * z)

/-- The common positive factor in the signed products of bath amplitudes. -/
def overlapScale (t z : ℝ) : ℝ :=
  Real.sqrt ((1 - z ^ 2) * (1 - t ^ 2) / (1 + schmidtRatio t z ^ 2))

/-- The signed product of the ideal and rank-two bath amplitudes at index `k`. -/
def overlapWeight (t z : ℝ) (k : ℕ) : ℝ :=
  overlapScale t z * (z * t) ^ k *
    (1 + schmidtRatio t z * t - (k : ℝ) * schmidtRatio t z * (1 - t ^ 2) / t)

private theorem one_sub_mul_pos {t z : ℝ} (hz : 0 < z) (hzt : z < t) (ht : t < 1) :
    0 < 1 - t * z :=
  sub_pos.mpr ((mul_le_of_le_one_left hz.le ht.le).trans_lt (hzt.trans ht))

private theorem one_sub_sq_pos {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) : 0 < 1 - x ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ hx₀ hx₁ (by decide : (2 : ℕ) ≠ 0))

private theorem overlapRadicand_pos {t z : ℝ} (hz : 0 < z) (hzt : z < t) (ht : t < 1) :
    0 < (1 - z ^ 2) * (1 - t ^ 2) / (1 + schmidtRatio t z ^ 2) :=
  div_pos (mul_pos (one_sub_sq_pos hz.le (hzt.trans ht))
    (one_sub_sq_pos (hz.trans hzt).le ht)) (by positivity)

/-- The signed overlap converges to the closed form obtained from two geometric moments. -/
theorem hasSum_overlapWeight {t z : ℝ} (hz : 0 < z) (hzt : z < t) (ht : t < 1) :
    HasSum (overlapWeight t z)
      (overlapScale t z * ((1 + schmidtRatio t z ^ 2) / (1 - t * z))) := by
  let s := schmidtRatio t z
  let d := 1 - t * z
  have ht₀ : 0 < t := hz.trans hzt
  have hd : 0 < d := one_sub_mul_pos hz hzt ht
  have hnorm : ‖z * t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hz ht₀), mul_comm z t]
    exact sub_pos.mp (one_sub_mul_pos hz hzt ht)
  have hpowers : HasSum (fun k : ℕ => (z * t) ^ k) (1 / d) := by
    simpa only [d, one_div, mul_comm t z] using hasSum_geometric_of_norm_lt_one hnorm
  have hmoment : HasSum (fun k : ℕ => (k : ℝ) * (z * t) ^ k) (z * t / d ^ 2) := by
    simpa only [d, mul_comm t z] using hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hsum : HasSum (overlapWeight t z)
      (overlapScale t z * ((1 + s * t) * (1 / d) -
        (s * (1 - t ^ 2) / t) * (z * t / d ^ 2))) := by
    refine (((hpowers.mul_left (1 + s * t)).sub
      (hmoment.mul_left (s * (1 - t ^ 2) / t))).mul_left (overlapScale t z)).congr_fun ?_
    intro k
    simp only [overlapWeight, s, div_eq_mul_inv]
    ring
  have hs : s * d = t - z := by
    change (t - z) / d * d = t - z
    exact div_mul_cancel₀ _ hd.ne'
  have hlinear : t * d - z * (1 - t ^ 2) = s * d := by
    rw [hs]
    dsimp [d]
    ring
  have hmomentValue : (1 + s * t) * (1 / d) - (s * (1 - t ^ 2) / t) *
      (z * t / d ^ 2) = (1 + s ^ 2) / d := by
    calc
      _ = (d + s * (t * d - z * (1 - t ^ 2))) / d ^ 2 := by
        field_simp [ht₀.ne', hd.ne'] <;> ring
      _ = _ := by
        rw [hlinear]
        field_simp [hd.ne'] <;> ring
  rwa [hmomentValue] at hsum

/-- Absolute summability holds throughout the nontrivial physical interval. -/
theorem summable_abs_overlapWeight {t z : ℝ} (hz : 0 < z) (hzt : z < t) (ht : t < 1) :
    Summable (fun k : ℕ => |overlapWeight t z k|) :=
  (hasSum_overlapWeight hz hzt ht).summable.abs

/-- The square of the signed overlap is the Schmidt truncation overlap. -/
theorem tsum_overlapWeight_sq {t z : ℝ} (hz : 0 < z) (hzt : z < t) (ht : t < 1) :
    (∑' k : ℕ, overlapWeight t z k) ^ 2 = 1 - schmidtRatio t z ^ 4 := by
  let s := schmidtRatio t z
  let d := 1 - t * z
  have hd : 0 < d := one_sub_mul_pos hz hzt ht
  have hs : s * d = t - z := by
    change (t - z) / d * d = t - z
    exact div_mul_cancel₀ _ hd.ne'
  have hproduct : (1 - z ^ 2) * (1 - t ^ 2) = (1 - s ^ 2) * d ^ 2 := by
    calc
      _ = d ^ 2 - (t - z) ^ 2 := by
        dsimp [d]
        ring
      _ = _ := by
        rw [← hs]
        ring
  have hscale : overlapScale t z ^ 2 = (1 - z ^ 2) * (1 - t ^ 2) / (1 + s ^ 2) :=
    Real.sq_sqrt (overlapRadicand_pos hz hzt ht).le
  have hplus : 1 + s ^ 2 ≠ 0 := (show 0 < 1 + s ^ 2 by positivity).ne'
  rw [(hasSum_overlapWeight hz hzt ht).tsum_eq]
  change (overlapScale t z * ((1 + s ^ 2) / d)) ^ 2 = 1 - s ^ 4
  rw [mul_pow, hscale, hproduct]
  field_simp [hd.ne', hplus] <;> ring

/-- The squared bath Hellinger affinity is strictly larger than the squared signed overlap. -/
theorem rankTwo_hellinger_strict {t z : ℝ} (hz : 0 < z) (hzt : z < t) (ht : t < 1) :
    1 - schmidtRatio t z ^ 4 < (∑' k : ℕ, |overlapWeight t z k|) ^ 2 := by
  have ht₀ : 0 < t := hz.trans hzt
  have hd := one_sub_mul_pos hz hzt ht
  have hs : 0 < schmidtRatio t z := div_pos (sub_pos.mpr hzt) hd
  have hscale : 0 < overlapScale t z := Real.sqrt_pos.mpr (overlapRadicand_pos hz hzt ht)
  let slope := schmidtRatio t z * (1 - t ^ 2) / t
  have hslope : 0 < slope := div_pos (mul_pos hs (one_sub_sq_pos ht₀.le ht)) ht₀
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + schmidtRatio t z * t) / slope)
  have hneg : 1 + schmidtRatio t z * t - (n : ℝ) * slope < 0 :=
    sub_neg.mpr ((div_lt_iff₀ hslope).mp hn)
  have hterm : (n : ℝ) * schmidtRatio t z * (1 - t ^ 2) / t = (n : ℝ) * slope := by
    simp only [slope, div_eq_mul_inv]
    ring
  have hwneg : overlapWeight t z n < 0 := by
    rw [overlapWeight, hterm]
    exact mul_neg_of_pos_of_neg (mul_pos hscale (pow_pos (mul_pos hz ht₀) n)) hneg
  have hsum := hasSum_overlapWeight hz hzt ht
  have habs := summable_abs_overlapWeight hz hzt ht
  have hgap : 0 < ∑' k : ℕ, (|overlapWeight t z k| - overlapWeight t z k) := by
    have hterm_pos : 0 < |overlapWeight t z n| - overlapWeight t z n :=
      sub_pos.mpr (hwneg.trans_le (abs_nonneg _))
    simpa only [tsum_zero] using
      (Summable.tsum_lt_tsum_of_nonneg
        (i := n) (f := fun _ : ℕ => (0 : ℝ))
        (g := fun k : ℕ => |overlapWeight t z k| - overlapWeight t z k)
        (fun _ => le_rfl) (fun k => sub_nonneg.mpr (le_abs_self (overlapWeight t z k)))
        hterm_pos (habs.sub hsum.summable))
  rw [habs.tsum_sub hsum.summable] at hgap
  have hlt : (∑' k : ℕ, overlapWeight t z k) < ∑' k : ℕ, |overlapWeight t z k| :=
    sub_pos.mp hgap
  have hnonneg : 0 ≤ ∑' k : ℕ, overlapWeight t z k := by
    rw [hsum.tsum_eq]
    exact mul_nonneg hscale.le (div_nonneg (by positivity) hd.le)
  rw [← tsum_overlapWeight_sq hz hzt ht]
  exact (sq_lt_sq₀ hnonneg (hnonneg.trans hlt.le)).2 hlt

end

end ThermalRankTwoFidelity

#print axioms ThermalRankTwoFidelity.hasSum_overlapWeight
#print axioms ThermalRankTwoFidelity.summable_abs_overlapWeight
#print axioms ThermalRankTwoFidelity.tsum_overlapWeight_sq
#print axioms ThermalRankTwoFidelity.rankTwo_hellinger_strict
