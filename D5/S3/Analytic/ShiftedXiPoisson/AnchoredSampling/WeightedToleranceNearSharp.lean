/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceNearSharp
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceNearSharp
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Continuity]
   utility: none
   digest: The normalized weighted share gain approaches eight in a joint small-scale limit. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The near-equality regime for the sharp weighted share gain. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp

open Set Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
  (weightedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (anchor discount endpoint endpoint_sub outer profile reciprocal slice_eq)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion
  (weighted_tolerance_expansion)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
  (geometry_resize sharpGainEndpointBound)

private theorem outer_bounds {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    1 / 2 ≤ outer s ∧ outer s ≤ 1 ∧ 0 ≤ anchor s ∧ anchor s ≤ 1 := by
  have hsqrt : Real.sqrt (1 - s) ≤ 1 :=
    (Real.sqrt_le_left zero_le_one).2 (by linarith only [hs.1])
  have hsqrt₀ := Real.sqrt_nonneg (1 - s)
  unfold anchor outer
  exact ⟨by linarith, by linarith, by linarith [hs.2], by linarith [hs.1]⟩

private theorem scaled_legal {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios) :
    t * z.2 ∈ Ioc (0 : ℝ) 1 ∧ z.1 / z.2 ∈ Ioo (0 : ℝ) 1 := by
  have hy : 0 < z.2 := hz.1.trans hz.2.1
  exact ⟨⟨mul_pos ht.1 hy, (mul_le_of_le_one_right ht.1.le hz.2.2).trans ht.2⟩,
    ⟨div_pos hz.1 hy, (div_lt_one hy).2 hz.2.1⟩⟩

private theorem endpoint_at_design {q γ t p : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios) :
    z.2 ^ 3 * weightedCost (q * p) (q * (1 - p)) γ t z.1 z.2 =
      endpoint γ q (t * z.2) p (z.1 / z.2) :=
  geometry_resize (mul_nonneg hq.le hp.1) (mul_nonneg hq.le (sub_nonneg.mpr hp.2))
    hγ.le ht hz.1 hz.2.1 hz.2.2

private theorem normalized_difference {q γ t p₁ p₂ : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1)
    (hp : p₁ < p₂) {z : ℝ × ℝ} (hz : z ∈ legalRatios) :
    (weightedCost (q * p₁) (q * (1 - p₁)) γ t z.1 z.2 -
      weightedCost (q * p₂) (q * (1 - p₂)) γ t z.1 z.2) / (q * (p₂ - p₁)) =
        discount (t * z.2) (z.1 / z.2) / z.2 ^ 3 := by
  have hy : 0 < z.2 := hz.1.trans hz.2.1
  have ⟨hs, hr⟩ := scaled_legal ht hz
  rw [div_eq_div_iff (mul_pos hq (sub_pos.mpr hp)).ne' (pow_pos hy 3).ne', mul_comm _ (z.2 ^ 3),
    mul_sub, endpoint_at_design hq hγ ht hp₁ hz, endpoint_at_design hq hγ ht hp₂ hz,
    endpoint_sub hs hp₁ hp₂ hq.le hγ.le hr, mul_comm]

private theorem discount_bounds {s r : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    (3 / 2) * (s / r) ≤ discount s r ∧ 3 / (1 - r) ≤ discount s r ∧
      3 * r ≤ discount s r - (8 - 2 * s) * outer s ∧
      (3 / 2) * (s / r) ≤ discount s r - (8 - 2 * s) * outer s := by
  have hA : 6 ≤ 8 - 2 * s := by linarith only [hs.2]
  have hA₀ : 0 ≤ 8 - 2 * s := by linarith only [hA]
  obtain ⟨ho, _, ha, _⟩ := outer_bounds hs
  have ho₀ : 0 ≤ outer s := by linarith only [ho]
  have hAo : 3 ≤ (8 - 2 * s) * outer s := by
    calc
      (3 : ℝ) = 6 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hA ho (by norm_num) hA₀
  have hgap := sub_pos.mpr hr.2
  have hs₀ := hs.1
  have hr₀ := hr.1
  have hsTerm : (3 / 2) * (s / r) ≤ (8 - 2 * s) * (s / r) / 4 := by
    have h := mul_le_mul_of_nonneg_right hA (div_nonneg hs₀.le hr₀.le)
    linarith only [h]
  have hrTerm : 3 * r ≤ (8 - 2 * s) * outer s * r / (1 - r) := by
    apply (le_div_iff₀ hgap).2
    have h := mul_le_mul_of_nonneg_right hAo hr₀.le
    nlinarith only [h, sq_nonneg r]
  have hfirst : 0 ≤ (8 - 2 * s) * (s / r) / 4 := by positivity
  have hsecond : 0 ≤ (8 - 2 * s) * outer s * r / (1 - r) := by positivity
  have hthird : 0 ≤ 2 * s * anchor s := by positivity
  have hbase : 0 ≤ (8 - 2 * s) * outer s := by positivity
  have hsplit : discount s r =
      (8 - 2 * s) * outer s + (8 - 2 * s) * (s / r) / 4 +
        (8 - 2 * s) * outer s * r / (1 - r) + 2 * s * anchor s := by
    unfold discount
    field_simp [hr₀.ne', hgap.ne']
    ring
  have hdivide : 3 / (1 - r) ≤ (8 - 2 * s) * outer s / (1 - r) :=
    div_le_div_of_nonneg_right hAo hgap.le
  have hsplit' : discount s r =
      (8 - 2 * s) * (s / r) / 4 + (8 - 2 * s) * outer s / (1 - r) + 2 * s * anchor s := by
    unfold discount
    ring
  exact ⟨by linarith only [hsplit, hsTerm, hbase, hsecond, hthird],
    by linarith only [hsplit', hdivide, hfirst, hthird],
    by linarith only [hsplit, hrTerm, hfirst, hthird],
    by linarith only [hsplit, hsTerm, hsecond, hthird]⟩

private theorem discount_margin {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ δ > (8 : ℝ), ∀ {s r : ℝ}, s ∈ Ioc (0 : ℝ) 1 → r ∈ Ioo (0 : ℝ) 1 →
      ε ≤ s → discount s r ≤ 9 → δ ≤ discount s r := by
  let K := Icc ε 1 ×ˢ Icc (ε / 6) (2 / 3)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK₀ : K.Nonempty := ⟨(ε, ε / 6), ⟨le_rfl, hε₁⟩, le_rfl, by linarith⟩
  have hrange {z : ℝ × ℝ} (hz : z ∈ K) :
      z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨⟨hε.trans_le hz.1.1, hz.1.2⟩,
      ⟨(by positivity : 0 < ε / 6).trans_le hz.2.1, hz.2.2.trans_lt (by norm_num)⟩⟩
  have hcont : ContinuousOn (fun z : ℝ × ℝ => discount z.1 z.2) K := by
    intro z hz
    have hr₀ := (hrange hz).2.1
    have hgap := sub_pos.mpr (hrange hz).2.2
    have hd₁ : 4 * z.2 ≠ 0 := by positivity
    have hd₂ : 1 - z.2 ≠ 0 := hgap.ne'
    have hc : ContinuousAt (fun w : ℝ × ℝ => discount w.1 w.2) z := by
      unfold discount anchor outer
      fun_prop
    exact hc.continuousWithinAt
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hK₀ hcont
  refine ⟨discount z.1 z.2, sharpGainEndpointBound (hrange hz).1 (hrange hz).2, ?_⟩
  intro s r hs hr hεs hD
  obtain ⟨h₁, h₂, _, _⟩ := discount_bounds hs hr
  have hlower := (div_le_iff₀ hr.1).1 (show s / r ≤ 6 by linarith only [h₁, hD])
  have hupper := (div_le_iff₀ (sub_pos.mpr hr.2)).1 (h₂.trans hD)
  exact hmin (show (s, r) ∈ K from ⟨⟨hεs, hs.2⟩, by linarith, by linarith⟩)

private theorem tendsto_discount {s r : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) (hsr : Tendsto (fun n => s n / r n) atTop (𝓝 0)) :
    Tendsto (fun n => discount (s n) (r n)) atTop (𝓝 8) := by
  have houter : Tendsto (fun n => outer (s n)) atTop (𝓝 1) := by
    have hc : Continuous outer := by unfold outer; fun_prop
    simpa [Function.comp_def, outer] using (hc.tendsto 0).comp hs
  have hanchor : Tendsto (fun n => anchor (s n)) atTop (𝓝 1) := by
    have hc : Continuous anchor := by unfold anchor outer; fun_prop
    simpa [Function.comp_def, anchor, outer] using (hc.tendsto 0).comp hs
  have hA := (tendsto_const_nhds (x := (8 : ℝ))).sub (hs.const_mul 2)
  have hgap := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  have hsum := (hsr.div_const 4).add (houter.div hgap (by norm_num))
  have h := (hA.mul hsum).add ((hs.const_mul 2).mul hanchor)
  have heq : (fun n => discount (s n) (r n)) =
      (fun n => (8 - 2 * s n) * (s n / r n / 4 + outer (s n) / (1 - r n)) +
        2 * s n * anchor (s n)) := by
    funext n
    unfold discount
    rw [div_div, mul_comm (r n) 4]
  rw [heq]
  simpa using h

private theorem discount_rates {s r : ℕ → ℝ} (hs : ∀ n, s n ∈ Ioc (0 : ℝ) 1)
    (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hD : Tendsto (fun n => discount (s n) (r n)) atTop (𝓝 8)) :
    Tendsto r atTop (𝓝 0) ∧ Tendsto (fun n => s n / r n) atTop (𝓝 0) := by
  have hs₀ : Tendsto s atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans (hs n).1, ?_⟩
    intro ε hε
    by_cases hε₁ : ε ≤ 1
    · obtain ⟨δ, hδ, hmargin⟩ := discount_margin hε hε₁
      filter_upwards [hD.eventually (gt_mem_nhds hδ),
        hD.eventually (gt_mem_nhds (by norm_num : (8 : ℝ) < 9))] with n hnδ hn₉
      exact lt_of_not_ge fun hn => hnδ.not_ge (hmargin (hs n) (hr n) hn hn₉.le)
    · exact Eventually.of_forall fun n => (hs n).2.trans_lt (lt_of_not_ge hε₁)
  have hcont : Continuous (fun u : ℝ => (8 - 2 * u) * outer u) := by
    unfold outer
    fun_prop
  have hbase : Tendsto (fun n => (8 - 2 * s n) * outer (s n)) atTop (𝓝 8) := by
    simpa [Function.comp_def, outer] using (hcont.tendsto 0).comp hs₀
  have he := hD.sub hbase
  have h₁ : Tendsto (fun n => (discount (s n) (r n) - (8 - 2 * s n) * outer (s n)) / 3)
      atTop (𝓝 0) := by simpa using he.div_const 3
  have h₂ : Tendsto (fun n => (discount (s n) (r n) - (8 - 2 * s n) * outer (s n)) / (3 / 2))
      atTop (𝓝 0) := by simpa using he.div_const (3 / 2)
  refine ⟨tendsto_const_nhds.squeeze h₁ (fun n => (hr n).1.le) ?_,
    tendsto_const_nhds.squeeze h₂ (fun n => div_nonneg (hs n).1.le (hr n).1.le) ?_⟩
  · intro n
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    rw [mul_comm]
    exact (discount_bounds (hs n) (hr n)).2.2.1
  · intro n
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)).2
    rw [mul_comm]
    exact (discount_bounds (hs n) (hr n)).2.2.2

private theorem endpoint_factored {q γ s p r : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let M := 8 + (8 - 2 * s) * (r / (1 - r))
    endpoint γ q s p r =
      γ * outer s * M + q * ((8 - 2 * s) * profile s p r * reciprocal r - p * anchor s * M) := by
  dsimp only
  rw [slice_eq hs hp hq.le hγ.le hr]
  ring

private theorem trial_cost {q γ t p : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    endpoint γ q t p (1 / 2) ≤ 16 * γ + 64 * q := by
  have hr : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ht₀ := ht.1.le
  have ht₁ := ht.2
  have hp₀ := hp.1
  obtain ⟨ho₀, ho₁, ha, _⟩ := outer_bounds ht
  have hA : 0 ≤ 8 - 2 * t := by linarith
  have hM : 0 ≤ 8 + (8 - 2 * t) := by positivity
  have hF : profile t p (1 / 2) ≤ 1 := by
    have hrad : Real.sqrt (1 - t * (1 / 2)) ≤ 1 :=
      (Real.sqrt_le_left zero_le_one).2 (by linarith)
    have hpt := mul_nonneg hp₀ ht₀
    unfold profile
    linarith
  have hOM : outer t * (8 + (8 - 2 * t)) ≤ 16 :=
    (mul_le_of_le_one_left hM ho₁).trans (by linarith)
  have hAF : (8 - 2 * t) * profile t p (1 / 2) ≤ 8 :=
    (mul_le_of_le_one_right hA hF).trans (by linarith)
  rw [endpoint_factored hq hγ ht hp hr]
  norm_num [reciprocal]
  have hsub : 0 ≤ p * anchor t * (8 + (8 - 2 * t)) := by positivity
  have hg := mul_le_mul_of_nonneg_left hOM hγ.le
  have hq' := mul_le_mul_of_nonneg_left
    (show (8 - 2 * t) * profile t p (1 / 2) * 8 - p * anchor t * (8 + (8 - 2 * t))
      ≤ 64 by linarith only [hAF, hsub]) hq.le
  linarith only [hg, hq']

private theorem small_ratio_cost {q γ s p r : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr₈ : r ≤ 1 / 8) :
    2 * q ≤ endpoint γ q s p r * r ^ 2 := by
  let A := 8 - 2 * s
  let M := 8 + A * (r / (1 - r))
  have hA₆ : 6 ≤ A := by dsimp [A]; linarith only [hs.2]
  have hA₀ : 0 ≤ A := by linarith only [hA₆]
  have hA₈ : A ≤ 8 := by dsimp [A]; linarith only [hs.1]
  have hr₀ := hr.1
  have hgap := sub_pos.mpr hr.2
  have hs₀ := hs.1.le
  have hp₀ := hp.1
  obtain ⟨ho, _, ha, ha₁⟩ := outer_bounds hs
  have ho₀ : 0 ≤ outer s := by linarith only [ho]
  have hfrac : r / (1 - r) ≤ 1 / 7 :=
    (div_le_iff₀ hgap).2 (by linarith only [hr₈])
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hM₁ : M ≤ 64 / 7 := by
    have h := mul_le_mul hA₈ hfrac (div_nonneg hr₀.le hgap.le) (by norm_num)
    dsimp [M]
    linarith only [h]
  have hF : 15 / 32 ≤ profile s p r := by
    have hps : p * s ≤ 1 := (mul_le_of_le_one_right hp₀ hs.2).trans hp.2
    have hpsr : p * s * r ≤ 1 / 8 :=
      (mul_le_of_le_one_left hr₀.le hps).trans hr₈
    unfold profile
    linarith only [Real.sqrt_nonneg (1 - s * r), hpsr]
  have hAF : 5 / 2 ≤ A * profile s p r := by
    calc
      (5 / 2 : ℝ) ≤ 6 * (15 / 32) := by norm_num
      _ ≤ _ := mul_le_mul hA₆ hF (by norm_num) hA₀
  have hR : 1 ≤ reciprocal r * r ^ 2 := by
    have hr₂ : 0 < r ^ 2 := pow_pos hr₀ 2
    have h : 1 / r ^ 2 ≤ reciprocal r := by
      unfold reciprocal
      have h₁ : 0 ≤ 1 / r := by positivity
      have h₂ : 0 ≤ 1 / (1 - r) := by positivity
      linarith only [h₁, h₂]
    exact (div_le_iff₀ hr₂).1 h
  have hpositive : 5 / 2 ≤ (A * profile s p r) * (reciprocal r * r ^ 2) := by
    nlinarith only [hAF, hR, mul_nonneg (sub_nonneg.mpr hAF) (sub_nonneg.mpr hR)]
  have hPH : p * anchor s ≤ 1 := (mul_le_of_le_one_right hp₀ ha₁).trans hp.2
  have hnegative : (p * anchor s * M) * r ^ 2 ≤ 1 / 2 := by
    have h := (mul_le_of_le_one_left hM₀ hPH).trans hM₁
    calc
      _ ≤ (64 / 7) * (1 / 8) ^ 2 :=
        mul_le_mul h (pow_le_pow_left₀ hr₀.le hr₈ 2) (sq_nonneg r) (by norm_num)
      _ ≤ _ := by norm_num
  have houter : 0 ≤ γ * outer s * M * r ^ 2 := by positivity
  have hinner : 2 ≤ (A * profile s p r * reciprocal r - p * anchor s * M) * r ^ 2 := by
    linarith only [hpositive, hnegative]
  have h := mul_le_mul_of_nonneg_left hinner hq.le
  rw [endpoint_factored hq hγ hs hp hr]
  change 2 * q ≤ (γ * outer s * M + q *
    (A * profile s p r * reciprocal r - p * anchor s * M)) * r ^ 2
  linear_combination h + houter

private theorem tolerance_ratio_le {q γ t p : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun w => weightedCost (q * p) (q * (1 - p)) γ t w.1 w.2) legalRatios z)
    (hr₈ : z.1 / z.2 ≤ 1 / 8) :
    q / γ ≤ 16 * (z.1 / z.2) ^ 2 := by
  let r := z.1 / z.2
  have ⟨hs, hr⟩ := scaled_legal ht hz
  have hy : 0 < z.2 := hz.1.trans hz.2.1
  have htrial := (hm (show ((1 / 2 : ℝ), (1 : ℝ)) ∈ legalRatios from
    ⟨by norm_num, by norm_num, le_rfl⟩)).trans (trial_cost hq hγ ht hp)
  have hupper : endpoint γ q (t * z.2) p r ≤ 16 * γ + 64 * q := by
    rw [← endpoint_at_design hq hγ ht hp hz]
    have hscaled := mul_le_mul_of_nonneg_left htrial (pow_nonneg hy.le 3)
    exact hscaled.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hy.le hz.2.2))
  have hlower := small_ratio_cost hq hγ hs hp hr hr₈
  have hq₂ := hlower.trans (mul_le_mul_of_nonneg_right hupper (sq_nonneg r))
  have hsmall : 64 * (q * r ^ 2) ≤ q := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr₈ 2) hq.le
    linarith only [h]
  apply (div_le_iff₀ hγ).2
  change q ≤ 16 * r ^ 2 * γ
  linarith only [hq₂, hsmall]

private theorem small_optimizer_expansion {q γ t p : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun w => weightedCost (q * p) (q * (1 - p)) γ t w.1 w.2) legalRatios z) :
    let η := (q / γ) ^ ((1 : ℝ) / 3)
    let u := (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)
    let k := u ^ 2 * ((1 - (1 + p) * t / 4) - 4) / 6
    η ≤ 1 / 32 → z.2 = 1 ∧ |z.1 - u * η - k * η ^ 2| ≤ 182 * η ^ 3 := by
  intro η u k hη
  have hratio := div_pos hq hγ
  have hη₀ : 0 < η := Real.rpow_pos_of_pos hratio _
  have hcubed : γ * η ^ 3 = q := by
    have h : η ^ 3 = q / γ := by
      dsimp [η]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio.le]
      norm_num
    rw [h, mul_div_cancel₀ _ hγ.ne']
  have hm' : IsMinOn (fun w => weightedCost (γ * η ^ 3 * p) (γ * η ^ 3 * (1 - p))
      γ t w.1 w.2) legalRatios z := by rwa [hcubed]
  have he := weighted_tolerance_expansion hγ hη₀ hη ht hp z hz hm'
  exact ⟨he.1, he.2.1⟩

private theorem optimizer_depth_limit {η t p : ℕ → ℝ} {z : ℕ → ℝ × ℝ}
    (hη₀ : ∀ n, 0 < η n) (ht₀ : ∀ n, 0 ≤ t n) (hp : ∀ n, p n ∈ Icc (0 : ℝ) 1)
    (hη : Tendsto η atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (he : ∀ᶠ n in atTop,
      let u := (4 / (1 + Real.sqrt (1 - t n))) ^ ((1 : ℝ) / 3)
      let k := u ^ 2 * ((1 - (1 + p n) * t n / 4) - 4) / 6
      |(z n).1 - u * η n - k * η n ^ 2| ≤ 182 * η n ^ 3) :
    Tendsto (fun n => (z n).1 / η n) atTop (𝓝 ((2 : ℝ) ^ ((1 : ℝ) / 3))) := by
  let u := fun n => (4 / (1 + Real.sqrt (1 - t n))) ^ ((1 : ℝ) / 3)
  let k := fun n => u n ^ 2 * ((1 - (1 + p n) * t n / 4) - 4) / 6
  let c := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hsqrt : Tendsto (fun n => Real.sqrt (1 - t n)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).sqrt
  have hb : Tendsto (fun n => 4 / (1 + Real.sqrt (1 - t n))) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (4 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt) (by norm_num)
    change Tendsto (fun n => 4 / (1 + Real.sqrt (1 - t n))) atTop
      (𝓝 ((4 : ℝ) / (1 + 1))) at h
    norm_num at h
    exact h
  have hu : Tendsto u atTop (𝓝 c) := hb.rpow_const (by norm_num)
  have hpt : Tendsto (fun n => (1 + p n) * t n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze (by simpa using ht.const_mul (2 : ℝ)) ?_ ?_
    · intro n
      exact mul_nonneg (by linarith only [(hp n).1]) (ht₀ n)
    · intro n
      exact mul_le_mul_of_nonneg_right (by linarith only [(hp n).2]) (ht₀ n)
  have hk : Tendsto k atTop (𝓝 (c ^ 2 * ((1 - 0 / 4) - 4) / 6)) :=
    ((hu.pow 2).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub (hpt.div_const 4)).sub
      (tendsto_const_nhds (x := (4 : ℝ))))).div_const 6
  have hkη : Tendsto (fun n => k n * η n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hk.mul hη
  have herr : Tendsto (fun n => (z n).1 / η n - u n - k n * η n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine tendsto_const_nhds.squeeze' (by simpa using (hη.pow 2).const_mul (182 : ℝ))
      (Eventually.of_forall fun n => abs_nonneg _) ?_
    filter_upwards [he] with n hn
    change |(z n).1 - u n * η n - k n * η n ^ 2| ≤ 182 * η n ^ 3 at hn
    have hident : ((z n).1 - u n * η n - k n * η n ^ 2) / η n =
        (z n).1 / η n - u n - k n * η n := by
      field_simp [(hη₀ n).ne']
    rw [← hident, abs_div, abs_of_pos (hη₀ n), div_le_iff₀ (hη₀ n)]
    convert hn using 1 <;> ring
  convert (herr.add hu).add hkη using 1
  · ext n
    ring
  · simp [c]

/-- The normalized difference of attained weighted costs converges to eight exactly when
the cube-root tolerance ratio and the scale divided by that ratio both converge to zero. -/
theorem weighted_anchor_share_gain_tendsto_eight_iff
    {q γ t p₁ p₂ : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hγ : ∀ n, 0 < γ n)
    (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1) (hp₁ : ∀ n, p₁ n ∈ Icc (0 : ℝ) 1)
    (hp₂ : ∀ n, p₂ n ∈ Icc (0 : ℝ) 1) (hp : ∀ n, p₁ n < p₂ n) :
    let cost := fun (n : ℕ) (p : ℝ) (z : ℝ × ℝ) =>
      weightedCost (q n * p) (q n * (1 - p)) (γ n) (t n) z.1 z.2
    ∀ {z₁ z₂ : ℕ → ℝ × ℝ}, (∀ n, z₁ n ∈ legalRatios) → (∀ n, z₂ n ∈ legalRatios) →
      (∀ n, IsMinOn (cost n (p₁ n)) legalRatios (z₁ n)) →
      (∀ n, IsMinOn (cost n (p₂ n)) legalRatios (z₂ n)) →
      let η := fun n => (q n / γ n) ^ ((1 : ℝ) / 3)
      let G := fun n => (cost n (p₁ n) (z₁ n) - cost n (p₂ n) (z₂ n)) /
        (q n * (p₂ n - p₁ n))
      Tendsto G atTop (𝓝 8) ↔
        Tendsto η atTop (𝓝 0) ∧ Tendsto (fun n => t n / η n) atTop (𝓝 0) := by
  intro cost z₁ z₂ hz₁ hz₂ hm₁ hm₂ η G
  let s₁ := fun n => t n * (z₁ n).2
  let r₁ := fun n => (z₁ n).1 / (z₁ n).2
  have hs₁ n : s₁ n ∈ Ioc (0 : ℝ) 1 := (scaled_legal (ht n) (hz₁ n)).1
  have hr₁ n : r₁ n ∈ Ioo (0 : ℝ) 1 := (scaled_legal (ht n) (hz₁ n)).2
  have hden n : 0 < q n * (p₂ n - p₁ n) := mul_pos (hq n) (sub_pos.mpr (hp n))
  have hdiff (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ legalRatios) :
      (cost n (p₁ n) z - cost n (p₂ n) z) / (q n * (p₂ n - p₁ n)) =
        discount (t n * z.2) (z.1 / z.2) / z.2 ^ 3 :=
    normalized_difference (hq n) (hγ n) (ht n) (hp₁ n) (hp₂ n) (hp n) hz
  have hleft n : discount (s₁ n) (r₁ n) ≤ G n := by
    have hy : 0 < (z₁ n).2 := (hz₁ n).1.trans (hz₁ n).2.1
    have hdisc : 0 ≤ discount (s₁ n) (r₁ n) :=
      (by norm_num : (0 : ℝ) ≤ 8).trans (sharpGainEndpointBound (hs₁ n) (hr₁ n)).le
    calc
      _ ≤ discount (s₁ n) (r₁ n) / (z₁ n).2 ^ 3 := (le_div_iff₀ (pow_pos hy 3)).2
        (mul_le_of_le_one_right hdisc (pow_le_one₀ hy.le (hz₁ n).2.2))
      _ ≤ _ := by
        rw [← hdiff n (hz₁ n)]
        exact div_le_div_of_nonneg_right (sub_le_sub_left (hm₂ n (hz₁ n)) _) (hden n).le
  have hη₀ n : 0 < η n := Real.rpow_pos_of_pos (div_pos (hq n) (hγ n)) _
  have small_expansions {p : ℕ → ℝ} {z : ℕ → ℝ × ℝ}
      (hp : ∀ n, p n ∈ Icc (0 : ℝ) 1) (hz : ∀ n, z n ∈ legalRatios)
      (hm : ∀ n, IsMinOn (cost n (p n)) legalRatios (z n))
      (hη : Tendsto η atTop (𝓝 0)) :
      ∀ᶠ n in atTop,
        let u := (4 / (1 + Real.sqrt (1 - t n))) ^ ((1 : ℝ) / 3)
        let k := u ^ 2 * ((1 - (1 + p n) * t n / 4) - 4) / 6
        (z n).2 = 1 ∧ |(z n).1 - u * η n - k * η n ^ 2| ≤ 182 * η n ^ 3 := by
    filter_upwards [hη.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))] with n hn
    exact small_optimizer_expansion (hq n) (hγ n) (ht n) (hp n) (hz n) (hm n) hn.le
  constructor
  · intro hG
    have hdiscount : Tendsto (fun n => discount (s₁ n) (r₁ n)) atTop (𝓝 8) :=
      tendsto_const_nhds.squeeze hG (fun n => (sharpGainEndpointBound (hs₁ n) (hr₁ n)).le) hleft
    obtain ⟨hr, hsr⟩ := discount_rates hs₁ hr₁ hdiscount
    -- The trial comparison applies before small-tolerance localization.
    have hratio : Tendsto (fun n => q n / γ n) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n => 16 * r₁ n ^ 2) atTop (𝓝 0) :=
        by simpa using (hr.pow 2).const_mul (16 : ℝ)
      refine tendsto_const_nhds.squeeze' hupper
        (Eventually.of_forall fun n => div_nonneg (hq n).le (hγ n).le) ?_
      filter_upwards [hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n h
      exact tolerance_ratio_le (hq n) (hγ n) (ht n) (hp₁ n) (hz₁ n) (hm₁ n) h.le
    have hη : Tendsto η atTop (𝓝 0) := hratio.rpow_const_nhds_zero (by norm_num)
    have hsmall := small_expansions hp₁ hz₁ hm₁ hη
    have hs : Tendsto s₁ atTop (𝓝 0) := by
      simpa only [zero_mul] using (hsr.mul hr).congr (fun n => div_mul_cancel₀ _ (hr₁ n).1.ne')
    have ht₀ : Tendsto t atTop (𝓝 0) := by
      refine hs.congr' ?_
      filter_upwards [hsmall] with n hn
      change t n * (z₁ n).2 = t n
      rw [hn.1, mul_one]
    have hxη := optimizer_depth_limit hη₀ (fun n => (ht n).1.le) hp₁ hη ht₀
      (hsmall.mono fun _ h => h.2)
    refine ⟨hη, ?_⟩
    have hprod := hsr.mul hxη
    refine (by simpa only [zero_mul] using hprod : Tendsto
      (fun n => s₁ n / r₁ n * ((z₁ n).1 / η n)) atTop (𝓝 0)).congr' ?_
    filter_upwards [hsmall] with n hn
    change t n * (z₁ n).2 / ((z₁ n).1 / (z₁ n).2) * ((z₁ n).1 / η n) = t n / η n
    rw [hn.1, mul_one, div_one]
    field_simp [(hz₁ n).1.ne', (hη₀ n).ne']
  · rintro ⟨hη, htη⟩
    have hsmall := small_expansions hp₂ hz₂ hm₂ hη
    have ht₀ : Tendsto t atTop (𝓝 0) := by
      have heq (n : ℕ) : t n / η n * η n = t n := div_mul_cancel₀ _ (hη₀ n).ne'
      simpa only [heq, mul_zero] using htη.mul hη
    have hxη := optimizer_depth_limit hη₀ (fun n => (ht n).1.le) hp₂ hη ht₀
      (hsmall.mono fun _ h => h.2)
    have hx : Tendsto (fun n => (z₂ n).1) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hxη.mul hη).congr (fun n => div_mul_cancel₀ _ (hη₀ n).ne')
    have htx : Tendsto (fun n => t n / (z₂ n).1) atTop (𝓝 0) := by
      have hc : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (by positivity)
      have ht_div := htη.div hxη hc
      change Tendsto (fun n => (t n / η n) / ((z₂ n).1 / η n)) atTop
        (𝓝 (0 / (2 : ℝ) ^ ((1 : ℝ) / 3))) at ht_div
      refine (by simpa only [zero_div] using ht_div : Tendsto
        (fun n => (t n / η n) / ((z₂ n).1 / η n)) atTop (𝓝 0)).congr ?_
      intro n
      field_simp [(hz₂ n).1.ne', (hη₀ n).ne']
    have hdiscount := tendsto_discount ht₀ hx htx
    refine tendsto_const_nhds.squeeze' hdiscount
      (Eventually.of_forall fun n => (sharpGainEndpointBound (hs₁ n) (hr₁ n)).le.trans (hleft n)) ?_
    filter_upwards [hsmall] with n hn
    have hub := div_le_div_of_nonneg_right (sub_le_sub_right (hm₁ n (hz₂ n)) (cost n (p₂ n) (z₂ n)))
      (hden n).le
    refine hub.trans_eq ?_
    rw [hdiff n (hz₂ n), hn.1, mul_one, div_one, one_pow, div_one]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
