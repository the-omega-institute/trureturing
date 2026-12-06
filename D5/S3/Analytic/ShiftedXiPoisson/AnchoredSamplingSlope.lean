/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Determine the sharp scale-linear displacement of the optimal three-reading ratio. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingSlope

open AnchoredOptimalSampling (threeDesignCost)
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingRatioThreshold (threshold original_cost_threshold)

private def OriginalMinimizer (t : ℝ) (z : ℝ × ℝ) : Prop :=
  z ∈ legalRatios ∧ IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios z

noncomputable def displacement (z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ := ((z t).1 - 2 / 3) / t

private noncomputable def root (t x : ℝ) : ℝ := Real.sqrt (1 - t * x)

private def factor (x s : ℝ) : ℝ := 4 - 10 * (1 - x) - (1 - x) ^ 2 * s

private theorem threshold_data {t : ℝ} (ht : t ∈ Ioc 0 1) {z : ℝ × ℝ}
    (hz : OriginalMinimizer t z) :
    z.2 = 1 ∧ z.1 ∈ Ioo (2 / 3) (5 / 7) ∧
      (∀ r ∈ Icc (2 / 3 : ℝ) (5 / 7), r < z.1 ↔ threshold r < t) ∧
      threshold z.1 = t := by
  obtain ⟨hout, hx, hcmp⟩ := original_cost_threshold ht hz.1 hz.2
  exact ⟨hout, hx, fun r hr => (hcmp r hr).1,
    (hcmp z.1 ⟨hx.1.le, hx.2.le⟩).2.mp rfl⟩

private theorem root_sq {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo (2 / 3) (5 / 7)) :
    root t x ^ 2 = 1 - t * x := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have htx := mul_le_of_le_one_left hx0 ht.2
  exact Real.sq_sqrt (by linarith [hx.2])

private theorem root_le_one {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo (2 / 3) (5 / 7)) :
    root t x ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  simpa [root] using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (mul_nonneg ht.1.le hx0))

private theorem stationarity {t x : ℝ} (ht : t ∈ Ioc 0 1)
    (hx : x ∈ Ioo (2 / 3) (5 / 7)) (heq : threshold x = t) :
    ((1 - x) ^ 2 - 10 * (1 - x) + 4) * root t x - 2 * (1 - x) -
      (1 - x) ^ 2 * root t x ^ 2 = 0 := by
  let u := 1 - x
  let a := u ^ 2 - 10 * u + 4
  let b := Real.sqrt (a ^ 2 - 8 * u ^ 3)
  let r := 4 * u / (a + b)
  have hx0 : 0 < x := by linarith [hx.1]
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx.2]
  have hu1 : u ≤ 1 / 3 := by dsimp [u]; linarith [hx.1]
  have ha : 2 / 3 ≤ a := by dsimp [a]; nlinarith only [hu1, sq_nonneg u]
  have ha2 : (2 / 3 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha _
  have hu3 : u ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu1 _
  have hb2 : b ^ 2 = a ^ 2 - 8 * u ^ 3 := Real.sq_sqrt (by linarith only [ha2, hu3])
  have hab : 0 < a + b := by linarith only [ha, Real.sqrt_nonneg (a ^ 2 - 8 * u ^ 3)]
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) hu0) hab.le
  change (1 - r ^ 2) / x = t at heq
  have hsq : root t x ^ 2 = r ^ 2 := by
    rw [root_sq ht hx]
    linarith only [(div_eq_iff hx0.ne').mp heq]
  have hr : root t x = r := by
    have hn : 0 ≤ root t x := Real.sqrt_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (ne_of_lt (pow_lt_pow_left₀ hlt hn (by decide : 2 ≠ 0))) hsq
    · exact (ne_of_lt (pow_lt_pow_left₀ hlt hr0 (by decide : 2 ≠ 0))) hsq.symm
  change a * root t x - 2 * u - u ^ 2 * root t x ^ 2 = 0
  rw [hr]
  change a * (4 * u / (a + b)) - 2 * u - u ^ 2 * (4 * u / (a + b)) ^ 2 = 0
  field_simp [hab.ne']
  linear_combination -2 * u * hb2

private theorem quotient_formula {t x : ℝ} (ht : t ∈ Ioc 0 1)
    (hx : x ∈ Ioo (2 / 3) (5 / 7)) (heq : threshold x = t) :
    (x - 2 / 3) / t = x * factor x (root t x) / (12 * (1 + root t x)) := by
  let s := root t x
  change (x - 2 / 3) / t = x * factor x s / (12 * (1 + s))
  have hs : 0 < 1 + s := by
    have h : 0 ≤ s := Real.sqrt_nonneg _
    linarith
  have hgap : 12 * (x - 2 / 3) = (1 - s) * factor x s := by
    have hp := stationarity ht hx heq
    change ((1 - x) ^ 2 - 10 * (1 - x) + 4) * s - 2 * (1 - x) -
      (1 - x) ^ 2 * s ^ 2 = 0 at hp
    unfold factor
    linear_combination hp
  have hrad : 1 - s = t * x / (1 + s) := by
    apply (eq_div_iff hs.ne').2
    have hs2 : s ^ 2 = 1 - t * x := root_sq ht hx
    nlinarith only [hs2]
  apply (div_eq_iff ht.1.ne').2
  calc
    x - 2 / 3 = (1 - s) * factor x s / 12 := by linarith only [hgap]
    _ = (x * factor x s / (12 * (1 + s))) * t := by
      rw [hrad]
      field_simp [hs.ne']

private theorem factor_pos {x s : ℝ} (hx : x ∈ Ioo (2 / 3) (5 / 7))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < factor x s := by
  have hu0 : 0 ≤ 1 - x := by linarith [hx.2]
  have hu1 : 1 - x ≤ 1 / 3 := by linarith [hx.1]
  have hu2 : (1 - x) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu1 _
  have hmul := mul_le_mul hu2 hs1 hs0 (by norm_num : 0 ≤ (1 / 3 : ℝ) ^ 2)
  unfold factor
  linarith only [hu1, hmul]

private theorem displacement_le {t x : ℝ} (ht : t ∈ Ioc 0 1)
    (hx : x ∈ Ioo (2 / 3) (5 / 7)) (heq : threshold x = t) :
    x ≤ 2 / 3 + t / 3 := by
  let s := root t x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := root_le_one ht hx
  have hfactor : factor x s ≤ 4 := by
    have hu0 : 0 ≤ 1 - x := by linarith [hx.2]
    unfold factor
    linarith only [hu0, mul_nonneg (sq_nonneg (1 - x)) hs0]
  have hquot : (x - 2 / 3) / t ≤ 1 / 3 := by
    rw [quotient_formula ht hx heq]
    change x * factor x s / (12 * (1 + s)) ≤ 1 / 3
    apply (div_le_iff₀ (by linarith only [hs0])).2
    calc
      x * factor x s ≤ 1 * 4 :=
        mul_le_mul (by linarith [hx.2]) hfactor (factor_pos hx hs0 hs1).le (by norm_num)
      _ ≤ (1 / 3) * (12 * (1 + s)) := by linarith only [hs0]
  have h := (div_le_iff₀ ht.1).mp hquot
  linarith only [h]

private theorem quotient_strict_order {t₁ t₂ x₁ x₂ : ℝ}
    (ht₁ : t₁ ∈ Ioc 0 1) (ht₂ : t₂ ∈ Ioc 0 1) (ht : t₁ < t₂)
    (hx₁ : x₁ ∈ Ioo (2 / 3) (5 / 7)) (hx₂ : x₂ ∈ Ioo (2 / 3) (5 / 7))
    (hx : x₁ < x₂) (heq₁ : threshold x₁ = t₁) (heq₂ : threshold x₂ = t₂) :
    (x₁ - 2 / 3) / t₁ < (x₂ - 2 / 3) / t₂ := by
  let s₁ := root t₁ x₁
  let s₂ := root t₂ x₂
  have hx₁0 : 0 < x₁ := by linarith [hx₁.1]
  have hx₂0 : 0 < x₂ := hx₁0.trans hx
  have hs₁0 : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂0 : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hprod : t₁ * x₁ < t₂ * x₂ := mul_lt_mul ht hx.le hx₁0 ht₂.1.le
  have hrad : 0 ≤ 1 - t₂ * x₂ := by
    linarith [mul_le_of_le_one_left hx₂0.le ht₂.2, hx₂.2]
  have hs : s₂ < s₁ := Real.sqrt_lt_sqrt hrad (by linarith only [hprod])
  have hu₂ : 0 ≤ 1 - x₂ := by linarith [hx₂.2]
  have hu : 1 - x₂ < 1 - x₁ := sub_lt_sub_left hx 1
  have hmul : (1 - x₂) ^ 2 * s₂ ≤ (1 - x₁) ^ 2 * s₁ :=
    mul_le_mul (pow_le_pow_left₀ hu₂ hu.le _) hs.le hs₂0 (sq_nonneg _)
  have hf : factor x₁ s₁ < factor x₂ s₂ := by
    unfold factor
    linarith only [hu, hmul]
  have hf₁ : 0 < factor x₁ s₁ := factor_pos hx₁ hs₁0 (root_le_one ht₁ hx₁)
  have hnum : x₁ * factor x₁ s₁ < x₂ * factor x₂ s₂ :=
    mul_lt_mul hx hf.le hf₁ hx₂0.le
  rw [quotient_formula ht₁ hx₁ heq₁, quotient_formula ht₂ hx₂ heq₂]
  change x₁ * factor x₁ s₁ / (12 * (1 + s₁)) < x₂ * factor x₂ s₂ / (12 * (1 + s₂))
  apply (div_lt_div_iff₀ (by linarith only [hs₁0]) (by linarith only [hs₂0])).2
  calc
    (x₁ * factor x₁ s₁) * (12 * (1 + s₂)) <
        (x₂ * factor x₂ s₂) * (12 * (1 + s₂)) :=
      mul_lt_mul_of_pos_right hnum (by linarith only [hs₂0])
    _ ≤ (x₂ * factor x₂ s₂) * (12 * (1 + s₁)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs])
        (mul_nonneg hx₂0.le (hf₁.trans hf).le)

private theorem scale_eventually_admissible :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 :=
  by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact ⟨ht.1, ht.2.le⟩

private theorem displacement_tendsto (z : ℝ → ℝ × ℝ)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    Tendsto (displacement z) (𝓝[>] (0 : ℝ)) (𝓝 (5 / 324)) := by
  let l := 𝓝[>] (0 : ℝ)
  let x : ℝ → ℝ := fun t => (z t).1
  have ht0 : Tendsto (fun t : ℝ => t) l (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hupper : Tendsto (fun t : ℝ => 2 / 3 + t / 3) l (𝓝 (2 / 3)) := by
    simpa using (ht0.div_const 3).const_add (2 / 3)
  have hx0 : Tendsto x l (𝓝 (2 / 3)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [scale_eventually_admissible] with t ht
      exact (threshold_data ht (hz t ht)).2.1.1.le
    · filter_upwards [scale_eventually_admissible] with t ht
      obtain ⟨_, hx, _, heq⟩ := threshold_data ht (hz t ht)
      exact displacement_le ht hx heq
  have hs0 : Tendsto (fun t => root t (x t)) l (𝓝 1) := by
    simpa [root] using ((ht0.mul hx0).const_sub 1).sqrt
  have hu0 : Tendsto (fun t => 1 - x t) l (𝓝 (1 - 2 / 3)) := hx0.const_sub 1
  have hf0 : Tendsto (fun t => factor (x t) (root t (x t))) l
      (𝓝 (4 - 10 * (1 - 2 / 3) - (1 - 2 / 3) ^ 2 * 1)) :=
    ((hu0.const_mul 10).const_sub 4).sub ((hu0.pow 2).mul hs0)
  have hd0 := (hs0.const_add 1).const_mul 12
  have hquot := (hx0.mul hf0).div hd0 (by norm_num)
  have hlimit : Tendsto (fun t => x t * factor (x t) (root t (x t)) /
      (12 * (1 + root t (x t)))) l (𝓝 (5 / 324)) := by
    convert hquot using 1
    norm_num
  apply hlimit.congr'
  filter_upwards [scale_eventually_admissible] with t ht
  obtain ⟨_, hx, _, heq⟩ := threshold_data ht (hz t ht)
  exact (quotient_formula ht hx heq).symm

/-- The sharp slope for any choice of minimizers of the original inverse matrix norm. -/
theorem original_minimizer_sharp_slope (z : ℝ → ℝ × ℝ)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, z t ∈ legalRatios ∧
      IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (z t)) :
    let q := displacement z
    (∀ t ∈ Ioc (0 : ℝ) 1, (z t).2 = 1) ∧
    StrictMonoOn q (Ioc (0 : ℝ) 1) ∧
    Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (5 / 324)) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t < (z t).1) ∧
    IsGreatest {c : ℝ | ∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + c * t ≤ (z t).1} (5 / 324) := by
  have hmono : StrictMonoOn (displacement z) (Ioc (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ ht
    obtain ⟨_, hx₁, _, heq₁⟩ := threshold_data ht₁ (hz t₁ ht₁)
    obtain ⟨_, hx₂, hcmp₂, heq₂⟩ := threshold_data ht₂ (hz t₂ ht₂)
    have hthreshold : threshold (z t₁).1 < t₂ := by rwa [heq₁]
    have hx := (hcmp₂ (z t₁).1 ⟨hx₁.1.le, hx₁.2.le⟩).2 hthreshold
    exact quotient_strict_order ht₁ ht₂ ht hx₁ hx₂ hx heq₁ heq₂
  have hlimit := displacement_tendsto z hz
  have hlower : ∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t < (z t).1 := by
    intro t ht
    have hhalf : t / 2 ∈ Ioc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle : 5 / 324 ≤ displacement z (t / 2) := by
      apply le_of_tendsto hlimit
      filter_upwards [Ioo_mem_nhdsGT hhalf.1] with s hs
      have hsin : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hhalf.2⟩
      exact (hmono hsin hhalf hs.2).le
    have hq : 5 / 324 < displacement z t :=
      hle.trans_lt (hmono hhalf ht (by linarith [ht.1]))
    have hmul := (lt_div_iff₀ ht.1).mp hq
    linarith only [hmul]
  refine ⟨fun t ht => (threshold_data ht (hz t ht)).1, hmono, hlimit, hlower,
    ⟨fun t ht => (hlower t ht).le, ?_⟩⟩
  intro c hc
  apply ge_of_tendsto hlimit
  filter_upwards [scale_eventually_admissible] with t ht
  have h := hc t ht
  exact (le_div_iff₀ ht.1).2 (by linarith only [h])

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingSlope
