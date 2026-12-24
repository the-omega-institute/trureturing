/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterOnlyInfimum
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterOnlyInfimum
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Real.Sqrt]
   utility: none
   digest: The outer-only inverse cost has a unique limiting design at its infimum. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-! With only the outer reading uncertain, the cost controls the distance to the boundary design. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum

open Set Filter
open scoped Topology
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingStability (triplePositiveFactor)
open AnchoredSamplingWeightedOuter (weightedCost weightedCost_eq_scalar)

attribute [local irreducible] weightedCost

private noncomputable def outerOnlyExtension (γ t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (4 * γ * (1 + Real.sqrt (1 - t * z.2)) / z.2 ^ 3) *
    (1 + (1 - t * z.2 / 4) * z.1 / (z.2 - z.1))

private theorem weightedCost_eq_extension {γ t : ℝ} {z : ℝ × ℝ}
    (hγ : 0 ≤ γ) (ht : t ∈ Ioc (0 : ℝ) 1) (hz : z ∈ legalRatios) :
    weightedCost 0 0 γ t z.1 z.2 = outerOnlyExtension γ t z := by
  rw [weightedCost_eq_scalar le_rfl le_rfl hγ ht hz.1 hz.2.1 hz.2.2]
  change ((8 - 2 * (t * z.2)) * ((0 + 0) * triplePositiveFactor t z.1 - 0 * t / (4 * z.1)) +
    (8 - 2 * (t * z.1)) * ((γ - 0) * triplePositiveFactor t z.2 + 0 * t / (4 * z.2))) /
    (z.2 - z.1) = _
  have hy := hz.1.trans hz.2.1
  simp only [zero_add, zero_mul, zero_div, sub_zero, mul_zero, add_zero]
  unfold outerOnlyExtension triplePositiveFactor
  field_simp [hy.ne', (sub_pos.mpr hz.2.1).ne']
  ring

private theorem extension_gap {γ t : ℝ} {z : ℝ × ℝ}
    (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1) (hz : z ∈ legalRatios) :
    let L := 4 * γ * (1 + Real.sqrt (1 - t))
    L * (3 * (1 - z.2) + 3 * z.1 / 4) ≤ outerOnlyExtension γ t z - L := by
  dsimp only
  let L := 4 * γ * (1 + Real.sqrt (1 - t))
  let F := 4 * γ * (1 + Real.sqrt (1 - t * z.2)) / z.2 ^ 3
  let Q := (1 - t * z.2 / 4) * z.1 / (z.2 - z.1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hy := hz.1.trans hz.2.1
  have hpow : 0 < z.2 ^ 3 := pow_pos hy _
  have hgap := sub_pos.mpr hz.2.1
  have hty : t * z.2 ≤ t := mul_le_of_le_one_right ht.1.le hz.2.2
  have hFnum : L ≤ 4 * γ * (1 + Real.sqrt (1 - t * z.2)) := by
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.sqrt_le_sqrt (sub_le_sub_left hty 1)) 1) (by positivity)
  have hpoly : (1 + 3 * (1 - z.2)) * z.2 ^ 3 ≤ 1 := by
    nlinarith only [mul_nonneg (sq_nonneg (1 - z.2))
      (show 0 ≤ 1 + 2 * z.2 + 3 * z.2 ^ 2 by positivity)]
  have hF : L * (1 + 3 * (1 - z.2)) ≤ F := by
    apply (le_div_iff₀ hpow).mpr
    rw [mul_assoc]
    exact (mul_le_of_le_one_right hL.le hpoly).trans hFnum
  have hF₀ : L ≤ F := (le_mul_of_one_le_right hL.le (by linarith [hz.2.2])).trans hF
  have hx₀ := hz.1.le
  have hx₄ : 0 ≤ 3 * z.1 / 4 := by positivity
  have hQ : 3 * z.1 / 4 ≤ Q := by
    apply (le_div_iff₀ hgap).mpr
    have hcoef : (3 / 4 : ℝ) ≤ 1 - t * z.2 / 4 := by linarith [ht.2]
    calc
      _ ≤ (3 * z.1 / 4) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hz.1, hz.2.2]) hx₄
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcoef hz.1.le
        nlinarith only [h]
  have hgapQ := mul_le_mul hF₀ hQ hx₄
    (hF₀.trans_lt' hL).le
  change L * (3 * (1 - z.2) + 3 * z.1 / 4) ≤ F * (1 + Q) - L
  linarith only [hF, hgapQ]

private theorem extension_limit {γ t : ℝ} {z : ℕ → ℝ × ℝ}
    (hz : Tendsto z atTop (𝓝 (0, 1))) :
    Tendsto (outerOnlyExtension γ t ∘ z) atTop (𝓝 (4 * γ * (1 + Real.sqrt (1 - t)))) := by
  have hcontinuous : ContinuousAt (outerOnlyExtension γ t) ((0, 1) : ℝ × ℝ) := by
    unfold outerOnlyExtension
    fun_prop (disch := norm_num)
  have h := hcontinuous.tendsto.comp hz
  simpa [outerOnlyExtension, Function.comp_def] using h

/-- The exact infimum and the convergence criterion for outer-only minimizing sequences. -/
theorem weighted_outer_only_infimum {γ t : ℝ}
    (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    let L := 4 * γ * (1 + Real.sqrt (1 - t))
    let cost := fun z : ℝ × ℝ => weightedCost 0 0 γ t z.1 z.2
    IsGLB (cost '' legalRatios) L ∧
      (∀ z ∈ legalRatios, L < cost z) ∧
      ∀ z : ℕ → ℝ × ℝ, (∀ n, z n ∈ legalRatios) →
        (Tendsto (cost ∘ z) atTop (𝓝 L) ↔ Tendsto z atTop (𝓝 (0, 1))) := by
  dsimp only
  let L := 4 * γ * (1 + Real.sqrt (1 - t))
  let cost := fun z : ℝ × ℝ => weightedCost 0 0 γ t z.1 z.2
  have hL : 0 < L := by dsimp [L]; positivity
  have hbound {z : ℝ × ℝ} (hz : z ∈ legalRatios) :
      L * (3 * (1 - z.2) + 3 * z.1 / 4) ≤ cost z - L := by
    dsimp only [cost]
    rw [weightedCost_eq_extension hγ.le ht hz]
    exact extension_gap hγ ht hz
  have hstrict (z : ℝ × ℝ) (hz : z ∈ legalRatios) : L < cost z := by
    have hp : 0 < L * (3 * (1 - z.2) + 3 * z.1 / 4) := by
      apply mul_pos hL
      linarith [hz.1, hz.2.2]
    linarith only [hbound hz, hp]
  have hreverse {z : ℕ → ℝ × ℝ} (hz : ∀ n, z n ∈ legalRatios)
      (hl : Tendsto z atTop (𝓝 (0, 1))) : Tendsto (cost ∘ z) atTop (𝓝 L) := by
    refine (extension_limit (γ := γ) (t := t) hl).congr fun n => ?_
    exact (weightedCost_eq_extension hγ.le ht (hz n)).symm
  have hinf : IsGLB (cost '' legalRatios) L := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hstrict z hz).le
    · intro l hl
      let z (n : ℕ) : ℝ × ℝ := (1 / (2 * ((n : ℝ) + 1)), 1)
      have hz (n : ℕ) : z n ∈ legalRatios := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        exact ⟨by dsimp [z]; positivity, (div_lt_one (by positivity)).mpr (by linarith), le_rfl⟩
      have hfirst : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have htend := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
        simpa only [div_div, mul_comm, zero_div] using htend
      have hlim : Tendsto z atTop (𝓝 (0, 1)) :=
        hfirst.prodMk_nhds tendsto_const_nhds
      exact ge_of_tendsto' (hreverse hz hlim) fun n =>
        hl (Set.mem_image_of_mem cost (hz n))
  refine ⟨hinf, hstrict, fun z hz => ⟨?_, hreverse hz⟩⟩
  intro hc
  have herr : Tendsto (fun n => (cost (z n) - L) / L) atTop (𝓝 0) := by
    change Tendsto (cost ∘ z) atTop (𝓝 L) at hc
    simpa only [Function.comp_def, sub_self, zero_div] using (hc.sub_const L).div_const L
  have hgap (n : ℕ) :
      3 * (1 - (z n).2) + 3 * (z n).1 / 4 ≤ (cost (z n) - L) / L :=
    (le_div_iff₀ hL).mpr (by simpa only [mul_comm L] using hbound (hz n))
  have hx : Tendsto (fun n => (z n).1) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hz n).1.le) ?_ (by simpa only [mul_zero] using herr.const_mul (4 / 3))
    intro n
    linarith [hgap n, (hz n).2.2]
  have hy0 : Tendsto (fun n => 1 - (z n).2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sub_nonneg.mpr (hz n).2.2) ?_ (by simpa only [zero_div] using herr.div_const 3)
    intro n
    linarith [hgap n, (hz n).1]
  have hy : Tendsto (fun n => (z n).2) atTop (𝓝 1) := by
    simpa using hy0.const_sub 1
  exact hx.prodMk_nhds hy

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum
