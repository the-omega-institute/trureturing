/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prime prefix cluster intervals and absolute equivalents at powers of ten. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.DecimalPrefixRate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # Prime prefix cluster intervals and absolute equivalents at powers of ten -/

open Real Set Filter
open scoped Topology
noncomputable section

namespace Hyman

/-- The logarithmic decade index tends to infinity over real cutoffs. -/
private theorem tendsto_K_atTop : Tendsto K atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 10))

theorem K_eq_of_decade {N : ℝ} {j : ℕ}
    (hl : (10 : ℝ)^j ≤ N) (hu : N < (10 : ℝ)^(j + 1)) : K N = j := by
  have hp : 0 < N := (by positivity : 0 < (10 : ℝ)^j).trans_le hl
  have h₁ : (j : ℝ) ≤ logb 10 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hp, Real.rpow_natCast]
    exact hl
  have h₂ : logb 10 N < (j + 1 : ℕ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hp, Real.rpow_natCast]
    exact hu
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt ((Nat.cast_nonneg j).trans h₁)).2 h₂)) (Nat.le_floor h₁)

/-- Approximate a significand by an integer cutoff within the prescribed decade. -/
def cutoffAt (s : ℝ) (j : ℕ) : ℕ :=
  if s = 10 then 10^(j + 1) - 1 else ⌊s * (10 : ℝ)^j⌋₊

private theorem cutoffAt_bounds {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) (j : ℕ) :
    let n : ℝ := cutoffAt s j
    ((10 : ℝ)^j ≤ n ∧ n < (10 : ℝ)^(j + 1)) ∧
      (s * 10^j - 1 ≤ n ∧ n ≤ s * 10^j) := by
  have h₁ : (1 : ℝ) ≤ (10 : ℝ)^j := one_le_pow₀ (by norm_num)
  by_cases h : s = 10
  · subst s
    have hcast : ((10^(j + 1) - 1 : ℕ) : ℝ) = (10 : ℝ)^(j + 1) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (10 : ℕ)^(j + 1)))]
      norm_cast
    dsimp only
    rw [cutoffAt, ite_eq_left (by rfl), hcast, pow_succ']
    constructor
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, by linarith⟩
  · have hx : 0 ≤ s * (10 : ℝ)^j := mul_nonneg (zero_le_one.trans hs.1) (by positivity)
    dsimp only
    rw [cutoffAt, ite_eq_right h]
    constructor
    · constructor
      · have hlow : (((10 : ℕ)^j : ℕ) : ℝ) ≤ s * (10 : ℝ)^j := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact le_mul_of_one_le_left (by positivity) hs.1
        have hf : (10 : ℕ)^j ≤ ⌊s * (10 : ℝ)^j⌋₊ := Nat.le_floor hlow
        exact_mod_cast hf
      · calc
          _ ≤ s * (10 : ℝ)^j := Nat.floor_le hx
          _ < _ := by
            rw [pow_succ']
            exact mul_lt_mul_of_pos_right (lt_of_le_of_ne hs.2 h) (by positivity)
    · exact ⟨by linarith [Nat.lt_floor_add_one (s * (10 : ℝ)^j)], Nat.floor_le hx⟩

/-- The integer rounding preserves the exact decade index at every stage. -/
private theorem K_cutoffAt {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) (j : ℕ) :
    K (cutoffAt s j : ℝ) = j :=
  K_eq_of_decade (cutoffAt_bounds hs j).1.1 (cutoffAt_bounds hs j).1.2

private theorem tendsto_ten_pow :
    Tendsto (fun j : ℕ ↦ (10 : ℝ)^j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private theorem tendsto_cutoffAt {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) :
    Tendsto (cutoffAt s) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(tendsto_atTop.1 tendsto_ten_pow (n : ℝ))] with j hj
  exact_mod_cast hj.trans (cutoffAt_bounds hs j).1.1

/-- The significand has one-sided rounding error at most one reciprocal decade. -/
private theorem cutoffAt_significand_error {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) (j : ℕ) :
    0 ≤ s - η (cutoffAt s j : ℝ) ∧
      s - η (cutoffAt s j : ℝ) ≤ 1 / (10 : ℝ)^j := by
  rw [η, K_cutoffAt hs j]
  have hp : 0 < (10 : ℝ)^j := by positivity
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).2 (cutoffAt_bounds hs j).2.2)
  · rw [sub_div' hp.ne']
    exact (div_le_div_iff_of_pos_right hp).2 (by linarith [(cutoffAt_bounds hs j).2.1])

private theorem tendsto_η_cutoffAt {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) :
    Tendsto (fun j : ℕ ↦ η (cutoffAt s j : ℝ)) atTop (𝓝 s) := by
  have hsmall : Tendsto (fun j : ℕ ↦ 1 / (10 : ℝ)^j) atTop (𝓝 0) :=
    tendsto_ten_pow.const_div_atTop 1
  have hdiff : Tendsto (fun j : ℕ ↦ s - η (cutoffAt s j : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
      (fun j ↦ (cutoffAt_significand_error hs j).1)
      (fun j ↦ (cutoffAt_significand_error hs j).2)
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := s)).sub hdiff

namespace DecimalBlock

private theorem continuousAt_mass (b : DecimalBlock) {s : ℝ} (hs : s ≠ 0) : ContinuousAt b.mass s := by
  unfold mass clippedEnd
  have hu : ContinuousAt (fun x ↦ max b.α (min b.β x)) s :=
    continuousAt_const.max (continuousAt_const.min continuousAt_id)
  exact ((continuousAt_const.add hu).sub continuousAt_const).div continuousAt_id hs

private theorem continuousOn_mass (b : DecimalBlock) : ContinuousOn b.mass (Icc (1 : ℝ) 10) :=
  fun _ hs ↦ (b.continuousAt_mass (zero_lt_one.trans_le hs.1).ne').continuousWithinAt

private theorem mass_left (b : DecimalBlock) {s : ℝ} (hs : s ≤ b.α) :
    b.mass s = (b.δ / 9) / s := by
  rw [mass, clippedEnd, min_eq_right (hs.trans b.bounds.2.1.le), max_eq_left hs, add_sub_cancel_right]

private theorem mass_middle (b : DecimalBlock) {s : ℝ} (ha : b.α ≤ s) (hb : s ≤ b.β) :
    b.mass s = (b.δ / 9 + s - b.α) / s := by
  rw [mass, clippedEnd, min_eq_right hb, max_eq_right ha]

private theorem mass_right (b : DecimalBlock) {s : ℝ} (hs : b.β ≤ s) :
    b.mass s = (10 * b.δ / 9) / s := by
  rw [mass, clippedEnd, min_eq_left hs, max_eq_right b.bounds.2.1.le]
  congr 1
  linarith [b.width]

theorem mass_ten (b : DecimalBlock) : b.mass 10 = b.δ / 9 := by
  rw [b.mass_right b.bounds.2.2]
  ring

private theorem δ_pos (b : DecimalBlock) : 0 < b.δ := by
  unfold δ
  positivity

private theorem δ_le_one (b : DecimalBlock) : b.δ ≤ 1 :=
  (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))

/-- The pieces are respectively decreasing, increasing, and decreasing. -/
private theorem mass_piece_monotonicity (b : DecimalBlock) :
    StrictAntiOn b.mass (Icc 1 b.α) ∧ StrictMonoOn b.mass (Icc b.α b.β) ∧
      StrictAntiOn b.mass (Icc b.β 10) := by
  have ha : 0 < b.α := zero_lt_one.trans_le b.bounds.1
  have hb : 0 < b.β := ha.trans b.bounds.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [b.mass_left hx.2, b.mass_left hy.2]
    exact div_lt_div_of_pos_left (by positivity [b.δ_pos]) (zero_lt_one.trans_le hx.1) hxy
  · intro x hx y hy hxy
    have rewrite_mass (s : ℝ) (hs : s ∈ Icc b.α b.β) :
        b.mass s = 1 - (b.α - b.δ / 9) / s := by
      rw [b.mass_middle hs.1 hs.2]
      field_simp [(ha.trans_le hs.1).ne']
      ring
    rw [rewrite_mass x hx, rewrite_mass y hy]
    exact sub_lt_sub_left
      (div_lt_div_of_pos_left (by linarith [b.bounds.1, b.δ_le_one]) (ha.trans_le hx.1) hxy) _
  · intro x hx y hy hxy
    rw [b.mass_right hx.1, b.mass_right hy.1]
    exact div_lt_div_of_pos_left (by positivity [b.δ_pos]) (hb.trans_le hx.1) hxy

theorem mass_extremal_values (b : DecimalBlock) :
    b.mass b.α = 1 / (9 * (b.value : ℝ)) ∧
      b.mass b.β = 10 / (9 * ((b.value : ℝ) + 1)) := by
  have ha : (0 : ℝ) < b.value := by
    exact_mod_cast (pow_pos (by decide : 0 < (10 : ℕ)) b.extra).trans_le b.lower
  have hq : (10 : ℝ)^b.extra ≠ 0 := by positivity
  constructor
  · rw [b.mass_left le_rfl, δ, α]
    field_simp
  · rw [b.mass_right le_rfl, δ, β]
    field_simp

/-- The entire closed significand interval maps onto the interval between the two cell extrema. -/
theorem image_mass_Icc (b : DecimalBlock) :
    b.mass '' Icc (1 : ℝ) 10 = Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) := by
  obtain ⟨ha, hab, hb⟩ := b.bounds
  obtain ⟨hl, hm, hr⟩ := b.mass_piece_monotonicity
  rw [← b.mass_extremal_values.1, ← b.mass_extremal_values.2]
  have hOne : b.mass 1 = b.δ / 9 := by rw [b.mass_left ha, div_one]
  have hA : b.mass b.α ≤ b.mass 10 := by
    rw [b.mass_ten, ← hOne]
    exact hl.antitoneOn ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
  have hB : b.mass 1 ≤ b.mass b.β := by
    rw [hOne, ← b.mass_ten]
    exact hr.antitoneOn ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    by_cases hsa : s ≤ b.α
    · exact ⟨hl.antitoneOn ⟨hs.1, hsa⟩ ⟨ha, le_rfl⟩ hsa,
        (hl.antitoneOn ⟨le_rfl, ha⟩ ⟨hs.1, hsa⟩ hs.1).trans hB⟩
    · have has := le_of_not_ge hsa
      by_cases hsb : s ≤ b.β
      · exact ⟨hm.monotoneOn ⟨le_rfl, hab.le⟩ ⟨has, hsb⟩ has,
          hm.monotoneOn ⟨has, hsb⟩ ⟨hab.le, le_rfl⟩ hsb⟩
      · have hbs := le_of_not_ge hsb
        exact ⟨hA.trans (hr.antitoneOn ⟨hbs, hs.2⟩ ⟨hb, le_rfl⟩ hs.2),
          hr.antitoneOn ⟨le_rfl, hb⟩ ⟨hbs, hs.2⟩ hbs⟩
  · have hsub : Icc b.α b.β ⊆ Icc (1 : ℝ) 10 := Icc_subset_Icc ha hb
    exact (intermediate_value_Icc hab.le (b.continuousOn_mass.mono hsub)).trans (image_mono hsub)

private theorem mass_extrema_strict (b : DecimalBlock) :
    1 / (9 * (b.value : ℝ)) < 10 / (9 * ((b.value : ℝ) + 1)) := by
  rw [← b.mass_extremal_values.1, ← b.mass_extremal_values.2]
  exact b.mass_piece_monotonicity.2.1 ⟨le_rfl, b.bounds.2.1.le⟩
    ⟨b.bounds.2.1.le, le_rfl⟩ b.bounds.2.1

end DecimalBlock
end Hyman

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology Asymptotics
noncomputable section

namespace Hyman.DecimalBlock

/-- The prefix proportion among all primes through the inclusive cutoff. -/
def primeRatio (b : DecimalBlock) (N : ℝ) : ℝ :=
  b.primeCount N / (Nat.primeCounting ⌊N⌋₊ : ℝ)

/-- The prefix proportion among primes with at least two decimal digits. -/
def twoDigitPrimeRatio (b : DecimalBlock) (N : ℝ) : ℝ :=
  b.primeCount N /
    (((Nat.primesLE ⌊N⌋₊).filter (fun p ↦ 2 ≤ (Nat.digits 10 p).length)).card : ℝ)

/-- The centered moment is the difference of two normalized integrals in the unit interval. -/
private theorem abs_centeredMoment_le_one (b : DecimalBlock) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) :
    |b.centeredMoment s| ≤ 1 := by
  have hm := b.moments hs
  obtain ⟨hp, hw⟩ := bounded_weight_moments
    (w := fun x ↦ weight b.value (s * x))
    ((weight_measurable b.value).comp (measurable_const.mul measurable_id))
    (fun x ↦ weight_nonneg b.value (s * x)) (fun x ↦ weight_le_one b.value (s * x))
  rw [hm.1] at hp
  rw [← hm.2, abs_le]
  exact ⟨by linarith [hw.1, hp.2], by linarith [hw.2, hp.1]⟩

private theorem residual_band_primeRatio (b : DecimalBlock) :
    ∀ᶠ N in (atTop : Filter ℝ),
      |b.primeRatio N - b.mass (η N) - b.prefixCoefficient (η N) / (K N : ℝ)| <
        3 / (K N : ℝ)^2 := by
  filter_upwards [eventually_ge_atTop ((10 : ℝ)^19)] with N hN
  obtain ⟨_, _, _, h, h'⟩ := b.strict_prefix_band hN
  exact h.trans h'

private theorem residual_band_twoDigitPrimeRatio (b : DecimalBlock) (hb : b.extra = 1) :
    ∀ᶠ N in (atTop : Filter ℝ),
      |b.twoDigitPrimeRatio N - b.mass (η N) - b.prefixCoefficient (η N) / (K N : ℝ)| <
        3 / (K N : ℝ)^2 := by
  filter_upwards [eventually_ge_atTop ((10 : ℝ)^19)] with N hN
  obtain ⟨_, _, _, _, h, h'⟩ := b.strict_two_digit_band hb hN
  exact h.trans h'

private theorem tendsto_ratio_sub_mass (b : DecimalBlock) {r : ℝ → ℝ}
    (hband : ∀ᶠ N in (atTop : Filter ℝ),
      |r N - b.mass (η N) - b.prefixCoefficient (η N) / (K N : ℝ)| <
        3 / (K N : ℝ)^2) :
    Tendsto (fun N ↦ r N - b.mass (η N)) atTop (𝓝 0) := by
  have hK : Tendsto (fun N ↦ (K N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_K_atTop
  have hi : Tendsto (fun N ↦ 1 / (K N : ℝ)) atTop (𝓝 0) := hK.const_div_atTop 1
  have hbound : Tendsto (fun N ↦ (1 / (K N : ℝ)) / log 10 + 3 * (1 / (K N : ℝ))^2)
      atTop (𝓝 0) := by
    simpa using (hi.div_const (log 10)).add ((hi.pow 2).const_mul 3)
  have hlog : 0 < log (10 : ℝ) := Real.log_pos (by norm_num)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall (fun _ ↦ abs_nonneg _)) ?_
  filter_upwards [hband, eventually_ge_atTop (1 : ℝ)] with N hN hN₁
  have hη := η_bounds hN₁
  have hm := b.abs_centeredMoment_le_one ⟨hη.1, hη.2.le⟩
  have hc : |b.prefixCoefficient (η N) / (K N : ℝ)| ≤ (1 / (K N : ℝ)) / log 10 := by
    rw [prefixCoefficient, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (K N : ℝ) by positivity),
      abs_div, abs_of_pos hlog]
    simpa only [div_div, mul_comm (log 10) (K N : ℝ)] using
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hm hlog.le) (Nat.cast_nonneg (K N))
  calc
    _ = |(r N - b.mass (η N) - b.prefixCoefficient (η N) / (K N : ℝ)) +
        b.prefixCoefficient (η N) / (K N : ℝ)| := by rw [sub_add_cancel]
    _ ≤ |r N - b.mass (η N) - b.prefixCoefficient (η N) / (K N : ℝ)| +
        |b.prefixCoefficient (η N) / (K N : ℝ)| := abs_add_le _ _
    _ ≤ 3 / (K N : ℝ)^2 + (1 / (K N : ℝ)) / log 10 := add_le_add hN.le hc
    _ = _ := by rw [div_pow, one_pow, mul_one_div, add_comm]

theorem primeRatio_sub_mass_tendsto_zero (b : DecimalBlock) :
    Tendsto (fun N ↦ b.primeRatio N - b.mass (η N)) atTop (𝓝 0) :=
  b.tendsto_ratio_sub_mass b.residual_band_primeRatio

theorem twoDigitPrimeRatio_sub_mass_tendsto_zero (b : DecimalBlock) (hb : b.extra = 1) :
    Tendsto (fun N ↦ b.twoDigitPrimeRatio N - b.mass (η N)) atTop (𝓝 0) :=
  b.tendsto_ratio_sub_mass (b.residual_band_twoDigitPrimeRatio hb)

private theorem tendsto_ratio_cutoffAt (b : DecimalBlock) {r : ℝ → ℝ}
    (he : Tendsto (fun N ↦ r N - b.mass (η N)) atTop (𝓝 0))
    {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) :
    Tendsto (fun j : ℕ ↦ r (cutoffAt s j : ℝ)) atTop (𝓝 (b.mass s)) := by
  have hn : Tendsto (fun j : ℕ ↦ (cutoffAt s j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_cutoffAt hs)
  have hm := (b.continuousAt_mass (zero_lt_one.trans_le hs.1).ne').tendsto.comp (tendsto_η_cutoffAt hs)
  simpa [Function.comp_def] using (he.comp hn).add hm

private theorem no_limit_of_mass_approximation (b : DecimalBlock) {r : ℝ → ℝ}
    (he : Tendsto (fun N ↦ r N - b.mass (η N)) atTop (𝓝 0)) :
    (∀ x, ¬ Tendsto r atTop (𝓝 x)) ∧
      (∀ x, ¬ Tendsto (fun n : ℕ ↦ r n) atTop (𝓝 x)) := by
  have hint (x : ℝ) (h : Tendsto (fun n : ℕ ↦ r n) atTop (𝓝 x)) : False := by
    obtain ⟨ha, hab, hb⟩ := b.bounds
    have hα : b.α ∈ Icc (1 : ℝ) 10 := ⟨ha, hab.le.trans hb⟩
    have hβ : b.β ∈ Icc (1 : ℝ) 10 := ⟨ha.trans hab.le, hb⟩
    have heα := tendsto_nhds_unique (b.tendsto_ratio_cutoffAt he hα) (h.comp (tendsto_cutoffAt hα))
    have heβ := tendsto_nhds_unique (h.comp (tendsto_cutoffAt hβ)) (b.tendsto_ratio_cutoffAt he hβ)
    exact (b.mass_piece_monotonicity.2.1 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).ne (heα.trans heβ)
  exact ⟨fun x h ↦ hint x (h.comp tendsto_natCast_atTop_atTop), hint⟩

private theorem cutoff_cluster_sets (b : DecimalBlock) {r : ℝ → ℝ}
    (he : Tendsto (fun N ↦ r N - b.mass (η N)) atTop (𝓝 0)) :
    {x | MapClusterPt x atTop r} =
      Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) ∧
    {x | MapClusterPt x atTop (fun n : ℕ ↦ r n)} =
      Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) := by
  have hreal : {x | MapClusterPt x atTop r} ⊆
      Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) := by
    intro x hx
    have hcluster : MapClusterPt x (atTop : Filter ℝ) r := hx
    obtain ⟨u, hu, hN⟩ := hcluster.exists_seq_tendsto
    have hm : Tendsto (fun j ↦ b.mass (η (u j))) atTop (𝓝 x) := by
      simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using hu.sub (he.comp hN)
    refine isClosed_Icc.mem_of_tendsto hm ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    rw [← b.image_mass_Icc]
    have hs := η_bounds hj
    exact ⟨_, ⟨hs.1, hs.2.le⟩, rfl⟩
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hint_to_real : {x | MapClusterPt x atTop (fun n : ℕ ↦ r n)} ⊆
      {x | MapClusterPt x atTop r} := fun _ hx ↦ MapClusterPt.of_comp hcast hx
  have hint : Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) ⊆
      {x | MapClusterPt x atTop (fun n : ℕ ↦ r n)} := by
    rw [← b.image_mass_Icc]
    rintro _ ⟨s, hs, rfl⟩
    exact MapClusterPt.of_comp (tendsto_cutoffAt hs) (b.tendsto_ratio_cutoffAt he hs).mapClusterPt
  exact ⟨Subset.antisymm hreal (hint.trans hint_to_real),
    Subset.antisymm (hint_to_real.trans hreal) hint⟩

/-- The cluster sets over real and integer cutoffs coincide for the all-primes ratio. -/
theorem primeRatio_cluster_sets (b : DecimalBlock) :
    {x | MapClusterPt x atTop b.primeRatio} =
      Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) ∧
    {x | MapClusterPt x atTop (fun n : ℕ ↦ b.primeRatio n)} =
      Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) :=
  b.cutoff_cluster_sets b.primeRatio_sub_mass_tendsto_zero

/-- The same cluster interval holds when only primes of length at least two are counted. -/
theorem twoDigitPrimeRatio_cluster_sets (b : DecimalBlock) (hb : b.extra = 1) :
    {x | MapClusterPt x atTop b.twoDigitPrimeRatio} =
      Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) ∧
    {x | MapClusterPt x atTop (fun n : ℕ ↦ b.twoDigitPrimeRatio n)} =
      Icc (1 / (9 * (b.value : ℝ))) (10 / (9 * ((b.value : ℝ) + 1))) :=
  b.cutoff_cluster_sets (b.twoDigitPrimeRatio_sub_mass_tendsto_zero hb)

theorem primeRatio_no_cutoff_limit (b : DecimalBlock) :
    (∀ x, ¬ Tendsto b.primeRatio atTop (𝓝 x)) ∧
      (∀ x, ¬ Tendsto (fun n : ℕ ↦ b.primeRatio n) atTop (𝓝 x)) :=
  b.no_limit_of_mass_approximation b.primeRatio_sub_mass_tendsto_zero

theorem twoDigitPrimeRatio_no_cutoff_limit (b : DecimalBlock) (hb : b.extra = 1) :
    (∀ x, ¬ Tendsto b.twoDigitPrimeRatio atTop (𝓝 x)) ∧
      (∀ x, ¬ Tendsto (fun n : ℕ ↦ b.twoDigitPrimeRatio n) atTop (𝓝 x)) :=
  b.no_limit_of_mass_approximation (b.twoDigitPrimeRatio_sub_mass_tendsto_zero hb)

theorem signed_two_digit_decade_limit (b : DecimalBlock) (hb : b.extra = 1) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) * (b.twoDigitPrimeRatio ((10 : ℝ)^j) - b.δ / 9))
      atTop (𝓝 (b.prefixCoefficient 1)) := by
  have hpow : Tendsto (fun j : ℕ ↦ (10 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hband := hpow.eventually (b.residual_band_twoDigitPrimeRatio hb)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat 3) (Eventually.of_forall (fun _ ↦ abs_nonneg _)) ?_
  filter_upwards [hband, eventually_ge_atTop 1] with j h hj
  change |b.twoDigitPrimeRatio ((10 : ℝ)^j) - b.mass (η ((10 : ℝ)^j)) -
    b.prefixCoefficient (η ((10 : ℝ)^j)) / (K ((10 : ℝ)^j) : ℝ)| < _ at h
  have hK : K ((10 : ℝ)^j) = j := by simp [K, Real.logb_pow]
  have hη : η ((10 : ℝ)^j) = 1 := by rw [η, hK, div_self (by positivity)]
  rw [hK, hη, b.mass_one] at h
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hj)
  have he :
      (j : ℝ) * (b.twoDigitPrimeRatio ((10 : ℝ)^j) - b.δ / 9) - b.prefixCoefficient 1 =
        (j : ℝ) * (b.twoDigitPrimeRatio ((10 : ℝ)^j) - b.δ / 9 -
          b.prefixCoefficient 1 / (j : ℝ)) := by
    field_simp
  rw [he, abs_mul, abs_of_pos hj₀]
  calc
    _ ≤ (j : ℝ) * (3 / (j : ℝ)^2) := mul_le_mul_of_nonneg_left h.le hj₀.le
    _ = _ := by field_simp

private theorem absolute_equivalent_of_signed_limit {u : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun j : ℕ ↦ (j : ℝ) * u j) atTop (𝓝 c)) :
    (fun j : ℕ ↦ |u j|) ~[atTop] (fun j : ℕ ↦ |c| / (j : ℝ)) := by
  have hne : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hpos : ∀ᶠ j : ℕ in atTop, (0 : ℝ) < j := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    exact_mod_cast (zero_lt_one.trans_le hj)
  have hnz : ∀ᶠ j : ℕ in atTop, |c| / (j : ℝ) ≠ 0 :=
    hpos.mono (fun _ hj ↦ div_ne_zero hne hj.ne')
  apply (Asymptotics.isEquivalent_iff_tendsto_one hnz).2
  have hlim := h.abs.div_const |c|
  rw [div_self hne] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with j hj
  simp only [Pi.div_apply, abs_mul, abs_of_pos hj]
  field_simp

/-- The absolute error at powers of ten is asymptotic to the nonzero inverse-decade term. -/
theorem primeRatio_absolute_decade_equivalent (b : DecimalBlock) :
    (fun j : ℕ ↦ |b.primeRatio ((10 : ℝ)^j) - b.δ / 9|) ~[atTop]
      (fun j : ℕ ↦ |b.prefixCoefficient 1| / (j : ℝ)) :=
  absolute_equivalent_of_signed_limit b.coefficient_one_ne_zero b.signed_decade_limit

theorem twoDigitPrimeRatio_absolute_decade_equivalent (b : DecimalBlock) (hb : b.extra = 1) :
    (fun j : ℕ ↦ |b.twoDigitPrimeRatio ((10 : ℝ)^j) - 1 / 90|) ~[atTop]
      (fun j : ℕ ↦ |b.prefixCoefficient 1| / (j : ℝ)) := by
  have hδ : b.δ / 9 = 1 / 90 := by norm_num [δ, hb]
  rw [← hδ]
  exact absolute_equivalent_of_signed_limit b.coefficient_one_ne_zero (b.signed_two_digit_decade_limit hb)

end Hyman.DecimalBlock
