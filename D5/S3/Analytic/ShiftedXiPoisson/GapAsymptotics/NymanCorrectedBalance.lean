/- GID: D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Transfer band stability and the limiting secant under a bounded depth correction. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement

/-! Bounded Lipschitz corrections preserve the leading three-node root scale. -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance

open NymanTruncatedBalanceDisplacement

def HasUniformGapCorrectionBound (correction : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ {p q : ℝ}, |p| ≤ 1 → |q| ≤ 1 →
    ∀ {a b : ℝ}, a ∈ Icc (1 / 2 : ℝ) (3 / 2) → b ∈ Icc (1 / 2 : ℝ) (3 / 2) →
      |correction p q a| ≤ A ∧
      |correction p q a - correction p q b| ≤ B * |a - b|

noncomputable def rescaledGapCorrection
    (correction : ℝ → ℝ → ℝ → ℝ) (k : ℕ) (p q l y : ℝ) : ℝ :=
  y ^ (k + 2) * correction p q (1 - l * y)

theorem bounded_rescaledGapCorrection
    (correction : ℝ → ℝ → ℝ → ℝ) (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) :
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {p q l : ℝ}, |p| ≤ 1 → |q| ≤ 1 → 0 ≤ l → l ≤ 1 → l * (3 * c / 2) ≤ 1 / 2 →
      ∀ {x y : ℝ}, x ∈ band → y ∈ band →
        |rescaledGapCorrection correction k p q l x| ≤ A ∧
        |rescaledGapCorrection correction k p q l x - rescaledGapCorrection correction k p q l y| ≤
          B * |x - y| := by
  dsimp only
  let c := limitScale k
  let R := 3 * c / 2
  let D : ℝ := ((k + 2 : ℕ) : ℝ) * R ^ (k + 1)
  let P := R ^ (k + 2)
  have hc := limitScale_pos k
  have hR : 0 ≤ R := by dsimp [R, c]; positivity
  obtain ⟨A, B, hA, hB, hAB⟩ := hbound
  refine ⟨P * A, D * A + P * B, by dsimp [P]; positivity,
    by dsimp [D, P]; positivity, ?_⟩
  intro p q l hp hq hl0 hl1 hlR x y hx hy
  have hx0 : 0 ≤ x := (show 0 ≤ c / 2 by positivity).trans hx.1
  have hy0 : 0 ≤ y := (show 0 ≤ c / 2 by positivity).trans hy.1
  have ha (z : ℝ) (hz0 : 0 ≤ z) (hzR : z ≤ R) :
      1 - l * z ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have hprod := mul_le_mul_of_nonneg_left hzR hl0
    have hupper : l * R ≤ 1 / 2 := hlR
    exact ⟨by linarith, by linarith [mul_nonneg hl0 hz0]⟩
  have hax := ha x hx0 hx.2
  have hay := ha y hy0 hy.2
  let U (z : ℝ) := correction p q (1 - l * z)
  have hUx : |U x| ≤ A := (hAB hp hq hax hax).1
  have hUy : |U y| ≤ A := (hAB hp hq hay hay).1
  have hU : |U x - U y| ≤ B * |x - y| := by
    have h := (hAB hp hq hax hay).2
    rw [show 1 - l * x - (1 - l * y) = -l * (x - y) by ring,
      abs_mul, abs_neg, abs_of_nonneg hl0] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hl1) hB)
  have hpow (z : ℝ) (hz0 : 0 ≤ z) (hzR : z ≤ R) : |z ^ (k + 2)| ≤ P := by
    rw [abs_of_nonneg (pow_nonneg hz0 _)]
    exact pow_le_pow_left₀ hz0 hzR _
  have hdiff : |x ^ (k + 2) - y ^ (k + 2)| ≤ D * |x - y| := by
    have h := abs_pow_sub_pow_le (a := x) (b := y) (n := k + 2)
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0, show k + 2 - 1 = k + 1 by omega] at h
    calc
      _ ≤ |x - y| * (↑(k + 2 : ℕ) : ℝ) * max x y ^ (k + 1) := h
      _ ≤ |x - y| * (↑(k + 2 : ℕ) : ℝ) * R ^ (k + 1) := by
        gcongr
        exact max_le hx.2 hy.2
      _ = _ := by dsimp only [D]; ring
  constructor
  · change |x ^ (k + 2) * U x| ≤ P * A
    rw [abs_mul]
    exact mul_le_mul (hpow x hx0 hx.2) hUx (abs_nonneg _) (pow_nonneg hR _)
  · change |x ^ (k + 2) * U x - y ^ (k + 2) * U y| ≤ (D * A + P * B) * |x - y|
    rw [show x ^ (k + 2) * U x - y ^ (k + 2) * U y =
        (x ^ (k + 2) - y ^ (k + 2)) * U x + y ^ (k + 2) * (U x - U y) by ring]
    calc
      _ ≤ |(x ^ (k + 2) - y ^ (k + 2)) * U x| + |y ^ (k + 2) * (U x - U y)| :=
        abs_add_le _ _
      _ ≤ (D * |x - y|) * A + P * (B * |x - y|) := by
        simp only [abs_mul]
        gcongr
        exact hpow y hy0 hy.2
      _ = _ := by ring

noncomputable def correctedGapBalance (correction : ℝ → ℝ → ℝ → ℝ)
    (k : ℕ) (p q l y : ℝ) : ℝ :=
  truncatedBalance k p q l y + gapNormalizer p q * rescaledGapCorrection correction k p q l y

theorem eventually_uniform_rescaledGapCorrection
    (correction : ℝ → ℝ → ℝ → ℝ) (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let l := fun t => gapScale k (p t) (q t)
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    let g t := rescaledGapCorrection correction k (p t) (q t) (l t)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ band, ∀ y ∈ band,
      |g t x| ≤ A ∧ |g t x - g t y| ≤ B * |x - y| := by
  let l := fun t => gapScale k (p t) (q t)
  let R := 3 * limitScale k / 2
  obtain ⟨hp, _, hl⟩ := gap_limits k hq hpq
  obtain ⟨A, B, hA, hB, h⟩ := bounded_rescaledGapCorrection correction hbound k
  have hp1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |p t| ≤ 1 := by
    have H := hp.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    exact H.mono fun _ ht => le_of_lt ht
  have hq1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |q t| ≤ 1 := by
    have H := hq.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    exact H.mono fun _ ht => le_of_lt ht
  have hl1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), l t ≤ 1 :=
    (hl.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun _ ht => le_of_lt ht
  have hlR : ∀ᶠ t in 𝓝[>] (0 : ℝ), l t * R ≤ 1 / 2 := by
    have H := hl.mul_const R
    rw [zero_mul] at H
    exact (H.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ ht => le_of_lt ht
  refine ⟨A, B, hA, hB, ?_⟩
  filter_upwards [hpq, hp1, hq1, hl1, hlR] with t ht hpt hqt hlt hRt
  intro x hx y hy
  exact h hpt hqt (gapScale_pos k ht.1 ht.2).le hlt hRt hx hy

theorem corrected_gap_balance_on_band
    (correction : ℝ → ℝ → ℝ → ℝ) (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let l := fun t => gapScale k (p t) (q t)
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    let f t := correctedGapBalance correction k (p t) (q t) (l t)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (f t) band ∧ StrictMonoOn (f t) band) ∧
    (∀ v ∈ band, Tendsto (fun t => f t v) (𝓝[>] 0)
      (𝓝 (2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1)))) := by
  let l := fun t => gapScale k (p t) (q t)
  let N := fun t => gapNormalizer (p t) (q t)
  let c := limitScale k
  let band := Icc (c / 2) (3 * c / 2)
  let L := ((k : ℝ) + 2) * (c / 2) ^ (k + 1)
  let f t := truncatedBalance k (p t) (q t) (l t)
  let g t := rescaledGapCorrection correction k (p t) (q t) (l t)
  have hc := limitScale_pos k
  have hL : 0 < L := by dsimp [L, c]; positivity
  obtain ⟨hp, hN, hl⟩ := gap_limits k hq hpq
  obtain ⟨A, B, hA, hB, hcorr⟩ :=
    eventually_uniform_rescaledGapCorrection correction hbound k p q hq hpq
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), N t * B < L := by
    have H := hN.mul_const B
    rw [zero_mul] at H
    exact H.eventually (Iio_mem_nhds hL)
  have hSlope := eventually_uniform_balance_slope k hp hq hl
  constructor
  · filter_upwards [hpq, hcorr, hsmall, hSlope] with t ht hg hs hd
    have hfg : ContinuousOn (f t) band := fun x hx =>
      (truncatedBalance_hasDerivAt k (p t) (q t) (l t) x
        (hd x hx).1).continuousAt.continuousWithinAt
    have hglip : LipschitzOnWith ⟨B, hB⟩ (g t) band :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq]
        change |g t x - g t y| ≤ B * |x - y|
        exact (hg x hx y hy).2
    refine ⟨hfg.add (continuousOn_const.mul hglip.continuousOn), ?_⟩
    intro x hx y hy hxy
    have hn : 0 < N t := by
      unfold N gapNormalizer
      exact mul_pos (mul_pos ht.1 (ht.1.trans ht.2)) (add_pos ht.1 (ht.1.trans ht.2))
    obtain ⟨v, hv, hvEq⟩ := balance_secant k (p t) (q t) (l t) hx hy
      (fun w hw => (hd w hw).1)
    rw [min_eq_left hxy.le, max_eq_right hxy.le] at hv
    have hv' : v ∈ band := ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
    have h₁ := mul_lt_mul_of_pos_right (hd v hv').2 (sub_pos.mpr hxy)
    change f t y - f t x = _ at hvEq
    rw [← hvEq] at h₁
    have hdiff := (hg y hy x hx).2
    rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at hdiff
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hdiff).1 hn.le
    change f t x + N t * g t x < f t y + N t * g t y
    nlinarith only [h₁, h₂, mul_pos (sub_pos.mpr hs) (sub_pos.mpr hxy)]
  · intro v hv
    have hzero : Tendsto (fun t => N t * g t v) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have H := hN.abs.mul_const A
      rw [abs_zero, zero_mul] at H
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ H
      filter_upwards [hcorr] with t ht
      rw [Real.dist_eq, sub_zero, abs_mul]
      exact mul_le_mul_of_nonneg_left (ht v hv v hv).1 (abs_nonneg _)
    change Tendsto (fun t => f t v + N t * g t v) (𝓝[>] 0) _
    simpa only [add_zero] using (truncatedBalance_tendsto k hp hq hl tendsto_const_nhds).add hzero

theorem eventually_unique_corrected_gap_root (correction : ℝ → ℝ → ℝ → ℝ)
    (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) :
    let c := limitScale k
    let f t := correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ Ioo (c / 2) (3 * c / 2), f t y = 0 ∧
      ∀ z ∈ Icc (c / 2) (3 * c / 2), f t z = 0 → z = y := by
  let c := limitScale k
  let lo := c / 2
  let hi := 3 * c / 2
  let f t := correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t))
  have hc : 0 < c := limitScale_pos k
  have hcp : c ^ (k + 2) = 2 * ((k : ℝ) + 1) := limitScale_pow k
  have hband : lo ≤ hi := by dsimp [lo, hi]; linarith
  have hleft : 2 * lo ^ (k + 2) - 4 * ((k : ℝ) + 1) < 0 := by
    have h := pow_lt_pow_left₀ (show lo < c by dsimp [lo]; linarith)
      (show 0 ≤ lo by dsimp [lo]; positivity) (by omega : k + 2 ≠ 0)
    linarith
  have hright : 0 < 2 * hi ^ (k + 2) - 4 * ((k : ℝ) + 1) := by
    have h := pow_lt_pow_left₀ (show c < hi by dsimp [hi]; linarith) hc.le
      (by omega : k + 2 ≠ 0)
    linarith
  obtain ⟨hmono, hlim⟩ := corrected_gap_balance_on_band correction hbound k p q hq hpq
  filter_upwards [hmono, (hlim lo ⟨le_rfl, hband⟩).eventually (Iio_mem_nhds hleft),
    (hlim hi ⟨hband, le_rfl⟩).eventually (Ioi_mem_nhds hright)] with t ht hl hr
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hband ht.1
    (show (0 : ℝ) ∈ Icc (f t lo) (f t hi) from ⟨hl.le, hr.le⟩)
  have hylo : lo < y := by
    refine lt_of_le_of_ne hy.1 ?_
    intro he
    have : f t lo = 0 := he ▸ hy0
    exact hl.ne this
  have hyhi : y < hi := by
    refine lt_of_le_of_ne hy.2 ?_
    intro he
    have : f t hi = 0 := he ▸ hy0
    exact hr.ne' this
  exact ⟨y, ⟨hylo, hyhi⟩, hy0, fun z hz hz0 => ht.2.injOn hz hy (hz0.trans hy0.symm)⟩

open NymanTruncatedBalanceDisplacement
  (gapScale_pow balanceSlope slope_continuousAt slope_at_origin tendsto_of_nonneg_power)

theorem corrected_gap_root_tendsto (correction : ℝ → ℝ → ℝ → ℝ)
    (hbound : HasUniformGapCorrectionBound correction) (k : ℕ) (p q w : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) :
    Tendsto w (𝓝[>] 0) (𝓝 (limitScale k)) := by
  let c := limitScale k
  let lo := c / 2
  let hi := 3 * c / 2
  have hc : 0 < c := limitScale_pos k
  have hcp : c ^ (k + 2) = 2 * ((k : ℝ) + 1) := limitScale_pow k
  have hlc : lo < c := by dsimp [lo]; linarith
  have hch : c < hi := by dsimp [hi]; linarith
  have hlo : 0 ≤ lo := by dsimp [lo]; positivity
  obtain ⟨hmono, hlim⟩ := corrected_gap_balance_on_band correction hbound k p q hq hpq
  apply tendsto_order.2
  constructor
  · intro a ha
    let v := max a lo
    have hvc : v < c := max_lt ha hlc
    have hv : v ∈ Icc lo hi := ⟨le_max_right _ _, hvc.le.trans hch.le⟩
    have hneg : 2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1) < 0 := by
      have h := pow_lt_pow_left₀ hvc (hlo.trans hv.1) (by omega : k + 2 ≠ 0)
      linarith
    filter_upwards [hw, hmono, (hlim v hv).eventually (Iio_mem_nhds hneg)] with t ht hm hsign
    apply (le_max_left a lo).trans_lt
    by_contra! h
    have hle := hm.2.monotoneOn ht.1 hv h
    rw [ht.2] at hle
    exact (not_le.mpr hsign) hle
  · intro b hb
    let v := min b hi
    have hcv : c < v := lt_min hb hch
    have hv : v ∈ Icc lo hi := ⟨hlc.le.trans hcv.le, min_le_right _ _⟩
    have hpos : 0 < 2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1) := by
      have h := pow_lt_pow_left₀ hcv hc.le (by omega : k + 2 ≠ 0)
      linarith
    filter_upwards [hw, hmono, (hlim v hv).eventually (Ioi_mem_nhds hpos)] with t ht hm hsign
    apply lt_of_lt_of_le _ (min_le_left b hi)
    by_contra! h
    have hle := hm.2.monotoneOn hv ht.1 h
    rw [ht.2] at hle
    exact (not_le.mpr hsign) hle

theorem corrected_gap_displacement
    (correction : ℝ → ℝ → ℝ → ℝ) (hbound : HasUniformGapCorrectionBound correction)
    (k : ℕ) (p q y w scale : ℝ → ℝ) (value : ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t)
    (hy : Tendsto y (𝓝[>] 0) (𝓝 (limitScale k)))
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
      correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0)
    (hF : Tendsto (fun t => correctedGapBalance correction k (p t) (q t)
      (gapScale k (p t) (q t)) (y t) / scale t) (𝓝[>] 0) (𝓝 value)) :
    Tendsto (fun t => (y t - w t) / scale t) (𝓝[>] 0)
      (𝓝 (value / (2 * ((k : ℝ) + 2) * limitScale k ^ (k + 1)))) := by
  let c := limitScale k
  change Tendsto y (𝓝[>] 0) (𝓝 c) at hy
  let l t := gapScale k (p t) (q t)
  let N t := gapNormalizer (p t) (q t)
  let band := Icc (c / 2) (3 * c / 2)
  let F t := correctedGapBalance correction k (p t) (q t) (l t)
  let f t := truncatedBalance k (p t) (q t) (l t)
  let g t := rescaledGapCorrection correction k (p t) (q t) (l t)
  have hc : 0 < c := limitScale_pos k
  obtain ⟨hp, hN, hl⟩ := gap_limits k hq hpq
  have hNpos {t : ℝ} (ht : 0 < p t ∧ p t < q t) : 0 < N t := by
    have hqt := ht.1.trans ht.2
    exact mul_pos (mul_pos ht.1 hqt) (add_pos ht.1 hqt)
  have hwlim : Tendsto w (𝓝[>] 0) (𝓝 c) :=
    corrected_gap_root_tendsto correction hbound k p q w hq hpq hw
  have hyband : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ∈ band :=
    (hy.eventually
      (Ioo_mem_nhds (show c / 2 < c by linarith) (show c < 3 * c / 2 by linarith))).mono
      fun _ ht => Ioo_subset_Icc_self ht
  let secant t v := v ∈ Icc (min (w t) (y t)) (max (w t) (y t)) ∧
    f t (y t) - f t (w t) = balanceSlope k (p t) (q t) (l t) v * (y t - w t)
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ v, secant t v := by
    filter_upwards [hw, hyband, eventually_uniform_balance_slope k hp hq hl] with t hwt hyt hst
    exact balance_secant k (p t) (q t) (l t) hwt.1 hyt fun v hv => (hst v hv).1
  classical
  let v t := if h : ∃ b, secant t b then h.choose else c
  have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), secant t (v t) :=
    hs.mono fun _ ht => by simpa only [v, dite_eq_left ht] using ht.choose_spec
  have hvlim : Tendsto v (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [min_self] using hwlim.min hy)
      (by simpa only [max_self] using hwlim.max hy)
      (hv.mono fun _ h => h.1.1) (hv.mono fun _ h => h.1.2)
  let slope t := balanceSlope k (p t) (q t) (l t) (v t)
  let D := 2 * ((k : ℝ) + 2) * c ^ (k + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hslim : Tendsto slope (𝓝[>] 0) (𝓝 D) := by
    simpa only [Function.comp_def, slope_at_origin, slope, D] using
      (slope_continuousAt k c).tendsto.comp ((hp.prodMk_nhds (hq.prodMk_nhds hl)).prodMk_nhds hvlim)
  let r t := N t * (g t (y t) - g t (w t)) / (y t - w t)
  obtain ⟨A, B, _, hB, hcorr⟩ :=
    eventually_uniform_rescaledGapCorrection correction hbound k p q hq hpq
  have hrlim : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have hbound := hN.mul_const B
    rw [zero_mul] at hbound
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound
    filter_upwards [hpq, hw, hyband, hcorr] with t ht hwt hyt hct
    rw [Real.dist_eq, sub_zero]
    by_cases h : y t = w t
    · simpa [r, h] using mul_nonneg (hNpos ht).le hB
    · have hd : 0 < |y t - w t| := abs_pos.mpr (sub_ne_zero.mpr h)
      dsimp only [r]
      rw [abs_div, abs_mul, abs_of_pos (hNpos ht), div_le_iff₀ hd, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hct (y t) hyt (w t) hwt.1).2 (hNpos ht).le
  have htotal := hslim.add hrlim
  rw [add_zero] at htotal
  have hquot := hF.div htotal hD.ne'
  refine hquot.congr' ?_
  filter_upwards [hw, hv, htotal.eventually (Ioi_mem_nhds hD)] with t hwt hvt hst
  have hs0 : slope t + r t ≠ 0 := (show 0 < slope t + r t from hst).ne'
  have hr : r t * (y t - w t) = N t * (g t (y t) - g t (w t)) := by
    by_cases h : y t = w t
    · simp [r, h]
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hdiff : F t (y t) = (slope t + r t) * (y t - w t) := by
    have hw0 : f t (w t) + N t * g t (w t) = 0 := hwt.2
    have hsec : f t (y t) - f t (w t) = slope t * (y t - w t) := hvt.2
    change f t (y t) + N t * g t (y t) = _
    linear_combination hsec + hw0 - hr
  change (F t (y t) / scale t) / (slope t + r t) = _
  rw [hdiff, div_div, mul_comm (scale t), mul_div_mul_left _ _ hs0]

end D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
