/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceFirstOrder
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceFirstOrder
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Continuity]
   utility: none
   digest: First-order excess of the normalized weighted anchor-share gain. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The first-order excess of the attained share-transfer gain. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder

open Set Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (anchor discount outer)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
  (normalized_difference small_optimizer_expansion optimizer_depth_limit)

private theorem discount_excess_split {t x : ℝ} (ht : t ≤ 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    discount t x - 8 =
      ((8 - 2 * t) * outer t / (1 - x)) * x +
        ((8 - 2 * t) / 4 - x * (4 / (1 + Real.sqrt (1 - t)) + t / 2)) * (t / x) := by
  have hs : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
  have hs' : (Real.sqrt (1 - t)) ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht)
  have hsden : (1 + Real.sqrt (1 - t)) ≠ 0 := by positivity
  have hg : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
  have houter : outer t - 1 = -t / (2 * (1 + Real.sqrt (1 - t))) := by
    unfold outer
    field_simp [hsden]
    nlinarith only [hs']
  have hbase :
      (8 - 2 * t) * outer t + 2 * t * anchor t - 8 =
        -t * (4 / (1 + Real.sqrt (1 - t)) + t / 2) := by
    calc
      _ = 8 * (outer t - 1) - t ^ 2 / 2 := by unfold anchor; ring
      _ = _ := by
        rw [houter]
        field_simp [hsden] <;> ring
  calc
    _ = ((8 - 2 * t) * outer t / (1 - x)) * x +
        ((8 - 2 * t) / 4) * (t / x) +
        ((8 - 2 * t) * outer t + 2 * t * anchor t - 8) := by
      unfold discount
      field_simp [hx.1.ne', hg]
      ring
    _ = _ := by
      rw [hbase]
      field_simp [hx.1.ne', hg, hsden]
      ring

private theorem tendsto_positive_weighted_mean
    {u v a b : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1)) (hv : Tendsto v atTop (𝓝 1))
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hden : ∀ n, 0 < a n + b n) :
    Tendsto (fun n => (a n * u n + b n * v n) / (a n + b n)) atTop (𝓝 1) := by
  have hu₀ := tendsto_iff_norm_sub_tendsto_zero.1 hu
  have hv₀ := tendsto_iff_norm_sub_tendsto_zero.1 hv
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simp only [Real.norm_eq_abs] at hu₀ hv₀ ⊢
  have hbound := hu₀.add hv₀
  rw [zero_add] at hbound
  refine tendsto_const_nhds.squeeze hbound (fun _ => abs_nonneg _) ?_
  intro n
  have heq : (a n * u n + b n * v n) / (a n + b n) - 1 =
      (a n * (u n - 1) + b n * (v n - 1)) / (a n + b n) := by
    field_simp [(hden n).ne']
    ring
  change |(a n * u n + b n * v n) / (a n + b n) - 1| ≤ |u n - 1| + |v n - 1|
  rw [heq, abs_div, abs_of_pos (hden n)]
  apply (div_le_iff₀ (hden n)).2
  calc
    _ ≤ |a n * (u n - 1)| + |b n * (v n - 1)| := abs_add_le _ _
    _ = a n * |u n - 1| + b n * |v n - 1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (ha n), abs_of_nonneg (hb n)]
    _ ≤ _ := by
      nlinarith only [mul_nonneg (ha n) (abs_nonneg (v n - 1)),
        mul_nonneg (hb n) (abs_nonneg (u n - 1))]

private theorem discount_relative_limit
    {t x d : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1)
    (hx : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (hd : ∀ n, 0 < d n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0))
    (hxd : Tendsto (fun n => x n / d n) atTop (𝓝 1)) :
    Tendsto (fun n => (discount (t n) (x n) - 8) / (8 * d n + 2 * t n / d n)) atTop
      (𝓝 1) := by
  have hx₀ : Tendsto x atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hxd.mul hd₀).congr (fun n => div_mul_cancel₀ _ (hd n).ne')
  have hsqrt : Tendsto (fun n => Real.sqrt (1 - t n)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht₀).sqrt
  have hsden := (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
  have houter : Tendsto (fun n => outer (t n)) atTop (𝓝 1) := by
    simpa [outer] using hsden.div_const 2
  have hbase : Tendsto (fun n => 8 - 2 * t n) atTop (𝓝 8) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ))).sub (ht₀.const_mul 2)
  have hgap : Tendsto (fun n => 1 - x n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx₀
  have ha₁ :
      Tendsto (fun n => ((8 - 2 * t n) * outer (t n) / (1 - x n)) / 8) atTop (𝓝 1) := by
    convert ((hbase.mul houter).div hgap one_ne_zero).div_const 8 using 1 <;> norm_num
  have hsratio :
      Tendsto (fun n => 4 / (1 + Real.sqrt (1 - t n))) atTop (𝓝 2) := by
    convert (tendsto_const_nhds (x := (4 : ℝ))).div hsden (by norm_num) using 1 <;> norm_num
  have hb₁ :
      Tendsto (fun n => ((8 - 2 * t n) / 4 -
        x n * (4 / (1 + Real.sqrt (1 - t n)) + t n / 2)) / 2) atTop (𝓝 1) := by
    convert ((hbase.div_const 4).sub (hx₀.mul (hsratio.add (ht₀.div_const 2)))).div_const 2
      using 1 <;> norm_num
  let a := fun n => 8 * d n
  let b := fun n => 2 * t n / d n
  let u := fun n => x n / d n * (((8 - 2 * t n) * outer (t n) / (1 - x n)) / 8)
  let v := fun n => (x n / d n)⁻¹ *
    (((8 - 2 * t n) / 4 - x n * (4 / (1 + Real.sqrt (1 - t n)) + t n / 2)) / 2)
  have hu : Tendsto u atTop (𝓝 1) := by simpa only [mul_one] using hxd.mul ha₁
  have hinv : Tendsto (fun n => (x n / d n)⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div hxd one_ne_zero
    change Tendsto (fun n => 1 / (x n / d n)) atTop (𝓝 (1 / (1 : ℝ))) at h
    simpa only [one_div, inv_one] using h
  have hv : Tendsto v atTop (𝓝 1) := by
    simpa only [mul_one] using hinv.mul hb₁
  have ha n : 0 < a n := mul_pos (by norm_num) (hd n)
  have hb n : 0 < b n := div_pos (mul_pos (by norm_num) (ht n).1) (hd n)
  refine (tendsto_positive_weighted_mean hu hv (fun n => (ha n).le) (fun n => (hb n).le)
    (fun n => add_pos (ha n) (hb n))).congr ?_
  intro n
  rw [discount_excess_split (ht n).2 (hx n)]
  dsimp [a, b, u, v]
  congr 1
  field_simp [(hd n).ne', (hx n).1.ne', (sub_pos.mpr (hx n).2).ne',
    show 1 + Real.sqrt (1 - t n) ≠ 0 by positivity]

/-- The first-order excess of the attained share-transfer gain is uniform in both shares
and valid at any relative rate of the vanishing scale and cube-root tolerance ratio. -/
theorem weighted_anchor_share_gain_first_order
    {q γ t p₁ p₂ : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hγ : ∀ n, 0 < γ n)
    (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1) (hp₁ : ∀ n, p₁ n ∈ Icc (0 : ℝ) 1)
    (hp₂ : ∀ n, p₂ n ∈ Icc (0 : ℝ) 1) (hp : ∀ n, p₁ n < p₂ n) :
    let cost := fun (n : ℕ) (p : ℝ) (z : ℝ × ℝ) =>
      weightedCost (q n * p) (q n * (1 - p)) (γ n) (t n) z.1 z.2
    ∀ {z₁ z₂ : ℕ → ℝ × ℝ}, (∀ n, z₁ n ∈ legalRatios) → (∀ n, z₂ n ∈ legalRatios) →
      (∀ n, IsMinOn (cost n (p₁ n)) legalRatios (z₁ n)) →
      (∀ n, IsMinOn (cost n (p₂ n)) legalRatios (z₂ n)) →
      let η := fun n => (q n / γ n) ^ ((1 : ℝ) / 3)
      let d := fun n => (2 : ℝ) ^ ((1 : ℝ) / 3) * η n
      let G := fun n => (cost n (p₁ n) (z₁ n) - cost n (p₂ n) (z₂ n)) /
        (q n * (p₂ n - p₁ n))
      Tendsto η atTop (𝓝 0) → Tendsto t atTop (𝓝 0) →
        Tendsto (fun n => (G n - 8) / (8 * d n + 2 * t n / d n)) atTop (𝓝 1) := by
  intro cost z₁ z₂ hz₁ hz₂ hm₁ hm₂ η d G hη ht₀
  let c := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hc : 0 < c := by positivity
  have hη₀ n : 0 < η n := Real.rpow_pos_of_pos (div_pos (hq n) (hγ n)) _
  have hd n : 0 < d n := mul_pos hc (hη₀ n)
  have hd₀ : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero] using hη.const_mul c
  have hden n : 0 < 8 * d n + 2 * t n / d n :=
    add_pos (mul_pos (by norm_num) (hd n)) (div_pos (mul_pos (by norm_num) (ht n).1) (hd n))
  have hscale n : 0 < q n * (p₂ n - p₁ n) := mul_pos (hq n) (sub_pos.mpr (hp n))
  have at_optimum {p : ℕ → ℝ} {z : ℕ → ℝ × ℝ} (hshare : ∀ n, p n ∈ Icc (0 : ℝ) 1)
      (hz : ∀ n, z n ∈ legalRatios) (hm : ∀ n, IsMinOn (cost n (p n)) legalRatios (z n)) :
      (∀ᶠ n in atTop, (z n).2 = 1) ∧
        Tendsto (fun n => (discount (t n) (z n).1 - 8) / (8 * d n + 2 * t n / d n))
          atTop (𝓝 1) := by
    have hevent : ∀ᶠ n in atTop,
        let u := (4 / (1 + Real.sqrt (1 - t n))) ^ ((1 : ℝ) / 3)
        let k := u ^ 2 * ((1 - (1 + p n) * t n / 4) - 4) / 6
        (z n).2 = 1 ∧ |(z n).1 - u * η n - k * η n ^ 2| ≤ 182 * η n ^ 3 := by
      filter_upwards [hη.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))] with n hn
      exact small_optimizer_expansion (hq n) (hγ n) (ht n) (hshare n) (hz n) (hm n) hn.le
    have hxη := optimizer_depth_limit hη₀ (fun n => (ht n).1.le) hshare hη ht₀
      (hevent.mono fun _ hn => hn.2)
    have hxd : Tendsto (fun n => (z n).1 / d n) atTop (𝓝 1) := by
      have hl := hxη.div_const c
      rw [div_self hc.ne'] at hl
      refine hl.congr fun n => ?_
      change (z n).1 / η n / c = (z n).1 / (c * η n)
      rw [div_div, mul_comm (η n) c]
    refine ⟨hevent.mono fun _ hn => hn.1, discount_relative_limit ht ?_ hd ht₀ hd₀ hxd⟩
    intro n
    exact ⟨(hz n).1, (hz n).2.1.trans_le (hz n).2.2⟩
  obtain ⟨hy₁, hlow⟩ := at_optimum hp₁ hz₁ hm₁
  obtain ⟨hy₂, hupp⟩ := at_optimum hp₂ hz₂ hm₂
  have same_design n {z : ℝ × ℝ} (hz : z ∈ legalRatios) (hy : z.2 = 1) :
      (cost n (p₁ n) z - cost n (p₂ n) z) / (q n * (p₂ n - p₁ n)) =
        discount (t n) z.1 := by
    have he := normalized_difference (hq n) (hγ n) (ht n) (hp₁ n) (hp₂ n) (hp n) hz
    change (weightedCost (q n * p₁ n) (q n * (1 - p₁ n)) (γ n) (t n) z.1 z.2 -
      weightedCost (q n * p₂ n) (q n * (1 - p₂ n)) (γ n) (t n) z.1 z.2) /
        (q n * (p₂ n - p₁ n)) = discount (t n) z.1
    simpa only [hy, mul_one, div_one, one_pow] using he
  refine hlow.squeeze' hupp ?_ ?_
  · filter_upwards [hy₁] with n hn
    apply div_le_div_of_nonneg_right (sub_le_sub_right ?_ 8) (hden n).le
    rw [← same_design n (hz₁ n) hn]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hm₂ n (hz₁ n)) _) (hscale n).le
  · filter_upwards [hy₂] with n hn
    apply div_le_div_of_nonneg_right (sub_le_sub_right ?_ 8) (hden n).le
    rw [← same_design n (hz₂ n) hn]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hm₁ n (hz₂ n)) _) (hscale n).le

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder
