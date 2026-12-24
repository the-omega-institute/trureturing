/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderSharpness
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderSharpness
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Construct critical big-O profiles with nonconvergent normalized cutoff curvature. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster
import Mathlib.Analysis.MeanInequalitiesPow

/-! Sharpness of the power primitive remainder condition for ordinary cutoff curvature. -/

open Asymptotics DyadicPulse Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

noncomputable section

namespace CostTransport.CutoffEnvelope

private theorem pairwise_holder_of_amplitude_and_slope {f : ℝ → ℝ} {K w α : ℝ}
    (hK : 0 ≤ K) (hw : 0 < w) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hamplitude : ∀ x y, |f x - f y| ≤ K * w ^ α)
    (hslope : ∀ x y, |f x - f y| ≤ K * w ^ α * (|x - y| / w)) :
    ∀ x y, |f x - f y| ≤ K * |x - y| ^ α := by
  intro x y
  have hbase : 0 ≤ K * w ^ α := mul_nonneg hK (Real.rpow_nonneg hw.le _)
  by_cases hd : |x - y| ≤ w
  · have hdist : 0 ≤ |x - y| / w := div_nonneg (abs_nonneg _) hw.le
    have hsmall : |x - y| / w ≤ 1 := (div_le_one hw).2 hd
    have hpower : |x - y| / w ≤ (|x - y| / w) ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hdist hsmall hα hα1
    calc
      |f x - f y| ≤ K * w ^ α * (|x - y| / w) := hslope x y
      _ ≤ K * w ^ α * (|x - y| / w) ^ α := mul_le_mul_of_nonneg_left hpower hbase
      _ = K * |x - y| ^ α := by
        rw [mul_assoc, ← Real.mul_rpow hw.le hdist, mul_div_cancel₀ _ hw.ne']
  · exact (hamplitude x y).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.le (le_of_not_ge hd) hα) hK)


private def scaledTent (a w height x : ℝ) : ℝ :=
  height * max (1 - |x - a| / w) 0

private theorem scaledTent_range (a : ℝ) {w height : ℝ}
    (hw : 0 < w) (hh : 0 ≤ height) (x : ℝ) :
    0 ≤ scaledTent a w height x ∧ scaledTent a w height x ≤ height := by
  unfold scaledTent
  refine ⟨mul_nonneg hh (le_max_right _ _), ?_⟩
  calc
    _ ≤ height * 1 := mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hw.le)) zero_le_one) hh
    _ = height := mul_one _

private theorem scaledTent_slope (a : ℝ) {w height : ℝ}
    (hw : 0 < w) (hh : 0 ≤ height) (x y : ℝ) :
    |scaledTent a w height x - scaledTent a w height y| ≤ height * (|x - y| / w) := by
  unfold scaledTent
  rw [← mul_sub, abs_mul, abs_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left _ hh
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - |x - a| / w - (1 - |y - a| / w) = (|y - a| - |x - a|) / w by ring,
    abs_div, abs_of_pos hw]
  apply div_le_div_of_nonneg_right _ hw.le
  convert abs_abs_sub_abs_le_abs_sub (y - a) (x - a) using 1
  rw [show y - a - (x - a) = y - x by ring, abs_sub_comm]

private theorem scaledTent_holder (a : ℝ) {w K α : ℝ}
    (hw : 0 < w) (hK : 0 ≤ K) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (x y : ℝ) :
    |scaledTent a w (K * w ^ α) x - scaledTent a w (K * w ^ α) y| ≤ K * |x - y| ^ α := by
  have hheight : 0 ≤ K * w ^ α := mul_nonneg hK (Real.rpow_nonneg hw.le _)
  refine pairwise_holder_of_amplitude_and_slope hK hw hα hα1 ?_
    (scaledTent_slope a hw hheight) x y
  intro x y
  obtain ⟨hx0, hx1⟩ := scaledTent_range a hw hheight x
  obtain ⟨hy0, hy1⟩ := scaledTent_range a hw hheight y
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem dyadicTent_holder {a r α : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hα1 : α ≤ 1)
    (x y : ℝ) :
    let w := a ^ (r / α) / 8
    |scaledTent a w (a ^ r) x - scaledTent a w (a ^ r) y| ≤ 8 ^ α * |x - y| ^ α := by
  dsimp only
  have hpositive : 0 < a ^ (r / α) / 8 := by positivity
  have heq : (8 : ℝ) ^ α * (a ^ (r / α) / 8) ^ α = a ^ r := by
    rw [Real.div_rpow (Real.rpow_nonneg ha.le _) (by norm_num),
      ← Real.rpow_mul ha.le, div_mul_cancel₀ r hα.ne']
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) α)]
  rw [← heq]
  exact scaledTent_holder a hpositive (by positivity) hα.le hα1 x y

private def powerWidth (β : ℝ) (n : ℕ) : ℝ := center n ^ β / 8

private theorem powerWidth_pos (β : ℝ) (n : ℕ) : 0 < powerWidth β n :=
  div_pos (Real.rpow_pos_of_pos (center_pos n) β) (by norm_num)

private theorem powerWidth_le {β : ℝ} (hβ : 1 ≤ β) (n : ℕ) :
    powerWidth β n ≤ center n / 8 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (center_pos n) ((center_le n).trans (by norm_num)) hβ

private theorem center_rpow_add (r : ℝ) (j k : ℕ) :
    center (j + k) ^ r = center k ^ r * ((1 / 2 : ℝ) ^ r) ^ j := by
  rw [center_add, Real.mul_rpow (center_pos k).le (by positivity),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num)]

private theorem summable_center_rpow {r : ℝ} (hr : 0 < r) :
    Summable fun n => center n ^ r := by
  have hb0 : 0 ≤ (1 / 2 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) _
  have hb1 : (1 / 2 : ℝ) ^ r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
  simpa only [← center_rpow_add, add_zero] using
    (summable_geometric_of_lt_one hb0 hb1).mul_left (center 0 ^ r)

private theorem scaledTent_zero {a w height x : ℝ} (hw : 0 < w)
    (hx : x ∉ Ioo (a - w) (a + w)) : scaledTent a w height x = 0 := by
  have hdist : w ≤ |x - a| := by
    by_contra! h
    rw [abs_lt] at h
    exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
  have hbranch : 1 - |x - a| / w ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hw, one_mul]
    exact hdist
  simp [scaledTent, max_eq_right hbranch]

private theorem center_separates_power_widths {β : ℝ} (hβ : 1 ≤ β) {j k : ℕ}
    (hjk : j < k) : center k + powerWidth β k < center j - powerWidth β j := by
  have hcenters := center_antitone (Nat.succ_le_of_lt hjk)
  rw [Nat.succ_eq_add_one, center_succ] at hcenters
  linarith [powerWidth_le hβ j, powerWidth_le hβ k, center_pos j]

private theorem dyadicTent_no_overlap {β r : ℝ} (hβ : 1 ≤ β)
    {x : ℝ} {j k : ℕ}
    (hj : scaledTent (center j) (powerWidth β j) (center j ^ r) x ≠ 0)
    (hk : scaledTent (center k) (powerWidth β k) (center k ^ r) x ≠ 0) : j = k := by
  have hjx : x ∈ Ioo (center j - powerWidth β j) (center j + powerWidth β j) := by
    by_contra h
    exact hj (scaledTent_zero (powerWidth_pos β j) h)
  have hkx : x ∈ Ioo (center k - powerWidth β k) (center k + powerWidth β k) := by
    by_contra h
    exact hk (scaledTent_zero (powerWidth_pos β k) h)
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact False.elim ((center_separates_power_widths hβ hlt).not_ge
      (le_of_lt (hjx.1.trans hkx.2)))
  · exact heq
  · exact False.elim ((center_separates_power_widths hβ hgt).not_ge
      (le_of_lt (hkx.1.trans hjx.2)))

private def powerPulse (β r : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  scaledTent (center n) (powerWidth β n) (center n ^ r) x

private theorem powerPulse_center (β r : ℝ) (n : ℕ) : powerPulse β r n (center n) = center n ^ r := by
  simp [powerPulse, scaledTent]

private theorem powerPulse_gap {β : ℝ} (hβ : 1 ≤ β) (r : ℝ) (n k : ℕ) :
    powerPulse β r k (3 / 4 * center n) = 0 := by
  apply scaledTent_zero (powerWidth_pos β k)
  intro h
  rcases le_or_gt k n with hkn | hnk
  · have hc := center_antitone hkn
    linarith [h.1, powerWidth_le hβ k, center_pos n]
  · have hc := center_antitone (Nat.succ_le_of_lt hnk)
    rw [Nat.succ_eq_add_one, center_succ] at hc
    linarith [h.2, powerWidth_le hβ k, center_pos n]

private theorem powerPulse_sum_center {β : ℝ} (hβ : 1 ≤ β) (r : ℝ) (n : ℕ) :
    (∑' k, powerPulse β r k (center n)) = center n ^ r := by
  rw [tsum_eq_single n, powerPulse_center]
  intro k hk
  by_contra hn
  refine hk (dyadicTent_no_overlap hβ hn ?_)
  change powerPulse β r n (center n) ≠ 0
  rw [powerPulse_center]
  exact (Real.rpow_pos_of_pos (center_pos n) r).ne'

private theorem powerPulse_sum_gap {β : ℝ} (hβ : 1 ≤ β) (r : ℝ) (n : ℕ) :
    (∑' k, powerPulse β r k (3 / 4 * center n)) = 0 := by
  simp only [powerPulse_gap hβ r n, tsum_zero]

private theorem powerPulse_range (β r : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ powerPulse β r n x ∧ powerPulse β r n x ≤ center n ^ r :=
  scaledTent_range _ (powerWidth_pos β n) (Real.rpow_nonneg (center_pos n).le _) x

private theorem powerPulse_continuous (β r : ℝ) (n : ℕ) : Continuous (powerPulse β r n) := by
  unfold powerPulse scaledTent
  fun_prop

private theorem powerPulse_sum_continuous {β r : ℝ} (hr : 0 < r) :
    Continuous fun x => ∑' n, powerPulse β r n x := by
  apply continuous_tsum (powerPulse_continuous β r) (summable_center_rpow hr)
  intro n x
  simpa only [Real.norm_of_nonneg (powerPulse_range β r n x).1] using
    (powerPulse_range β r n x).2

private theorem powerPulse_support (β r : ℝ) (n : ℕ) :
    Function.support (powerPulse β r n) ⊆
      Ioc (center n - powerWidth β n) (center n + powerWidth β n) := by
  intro x hx
  have hin : x ∈ Ioo (center n - powerWidth β n) (center n + powerWidth β n) := by
    by_contra h
    exact hx (scaledTent_zero (powerWidth_pos β n) h)
  exact ⟨hin.1, hin.2.le⟩

private theorem powerPulse_integrable (β r : ℝ) (n : ℕ) :
    Integrable (powerPulse β r n) :=
  (powerPulse_continuous β r n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((powerPulse_support β r n).trans Ioc_subset_Icc_self))

private theorem powerPulse_total_le (β r : ℝ) (n : ℕ) :
    (∫ x, powerPulse β r n x) ≤ center n ^ (r + β) / 4 := by
  have hlr : center n - powerWidth β n ≤ center n + powerWidth β n := by
    linarith [powerWidth_pos β n]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (powerPulse_support β r n)]
  have hnorm (x : ℝ) (_ : x ∈ uIoc (center n - powerWidth β n) (center n + powerWidth β n)) :
      ‖powerPulse β r n x‖ ≤ center n ^ r := by
    rw [Real.norm_of_nonneg (powerPulse_range β r n x).1]
    exact (powerPulse_range β r n x).2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [abs_of_nonneg (sub_nonneg.mpr hlr)] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [Real.rpow_add (center_pos n)]
  unfold powerWidth
  ring

private theorem powerPulse_primitive_le (β r : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, powerPulse β r n x) ≤ center n ^ (r + β) / 4 := by
  rw [intervalIntegral.integral_of_le ht]
  exact (setIntegral_le_integral (powerPulse_integrable β r n)
    (Eventually.of_forall fun x => (powerPulse_range β r n x).1)).trans
    (powerPulse_total_le β r n)

private theorem powerPulse_primitive_zero {β : ℝ} (hβ : 1 ≤ β) (r : ℝ) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (hsmall : (8 / 7) * t < center n) :
    (∫ x in 0..t, powerPulse β r n x) = 0 := by
  rw [intervalIntegral.integral_of_le ht]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))]
  · simp
  · intro x hx
    apply scaledTent_zero (powerWidth_pos β n)
    intro hs
    linarith [hs.1, hx.2, powerWidth_le hβ n]

private theorem powerPulse_geometric_tail {t q : ℝ} (ht : 0 < t) (hq : 0 < q)
    {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) (hle : ∀ n, F n ≤ center n ^ q / 4)
    (hzero : ∀ n, (8 / 7) * t < center n → F n = 0) :
    (∑' n, F n) ≤ ((8 / 7) * t) ^ q / 4 * (1 - (1 / 2 : ℝ) ^ q)⁻¹ := by
  have hsum : Summable F := by
    refine ((summable_center_rpow hq).mul_right (1 / 4 : ℝ)).of_norm_bounded fun n => ?_
    simpa [Real.norm_of_nonneg (hF n), div_eq_mul_inv] using hle n
  have hl := tendsto_center_right.mono_right nhdsWithin_le_nhds
  have hex : ∃ n, center n ≤ (8 / 7) * t := by
    obtain ⟨n, hn⟩ := (hl.eventually
      (eventually_lt_nhds (by positivity : (0 : ℝ) < (8 / 7) * t))).exists
    exact ⟨n, hn.le⟩
  let N := Nat.find hex
  have hN : center N ≤ (8 / 7) * t := Nat.find_spec hex
  have hpre (n : ℕ) (hn : n < N) : F n = 0 :=
    hzero n (lt_of_not_ge (Nat.find_min hex hn))
  have hb0 : 0 ≤ (1 / 2 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) _
  have hb1 : (1 / 2 : ℝ) ^ q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hq
  have hgeom := (summable_geometric_of_lt_one hb0 hb1).mul_left (center N ^ q / 4)
  rw [← hsum.sum_add_tsum_nat_add N,
    Finset.sum_eq_zero (fun k hk => hpre k (Finset.mem_range.mp hk)), zero_add]
  calc
    ∑' j, F (j + N) ≤ ∑' j : ℕ, (center N ^ q / 4) * ((1 / 2 : ℝ) ^ q) ^ j := by
      apply ((summable_nat_add_iff N).2 hsum).tsum_le_tsum _ hgeom
      intro j
      rw [show center N ^ q / 4 * ((1 / 2 : ℝ) ^ q) ^ j = center (j + N) ^ q / 4 by
        rw [center_rpow_add]; ring]
      exact hle (j + N)
    _ = (center N ^ q / 4) * (1 - (1 / 2 : ℝ) ^ q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hb0 hb1]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (center_pos N).le hN hq.le) (by norm_num))
        (inv_nonneg.mpr (sub_nonneg.mpr hb1.le))

private theorem powerPulse_primitive_bound {β r : ℝ} (hβ : 1 ≤ β) (hr : 0 < r)
    {t : ℝ} (ht : 0 < t) :
    (∫ x in 0..t, ∑' n, powerPulse β r n x) ≤
      ((8 / 7) * t) ^ (r + β) / 4 * (1 - (1 / 2 : ℝ) ^ (r + β))⁻¹ := by
  let μ := volume.restrict (Ioc 0 t)
  let F := fun n : ℕ => ∫ x, powerPulse β r n x ∂μ
  have hq : 0 < r + β := by linarith
  have hF (n : ℕ) : 0 ≤ F n := integral_nonneg fun x => (powerPulse_range β r n x).1
  have hle (n : ℕ) : F n ≤ center n ^ (r + β) / 4 := by
    simpa only [intervalIntegral.integral_of_le ht.le, F, μ] using
      powerPulse_primitive_le β r n ht.le
  have hzero (n : ℕ) (hn : (8 / 7) * t < center n) : F n = 0 := by
    simpa only [intervalIntegral.integral_of_le ht.le, F, μ] using
      powerPulse_primitive_zero hβ r n ht.le hn
  have hsum : Summable F := by
    refine ((summable_center_rpow hq).mul_right (1 / 4 : ℝ)).of_norm_bounded fun n => ?_
    simpa [Real.norm_of_nonneg (hF n), div_eq_mul_inv] using hle n
  have hnorm : Summable fun n => ∫ x, ‖powerPulse β r n x‖ ∂μ := by
    simpa only [Real.norm_of_nonneg (powerPulse_range β r _ _).1, F] using hsum
  rw [intervalIntegral.integral_of_le ht.le]
  change (∫ x, ∑' n, powerPulse β r n x ∂μ) ≤ _
  rw [← integral_tsum_of_summable_integral_norm
    (fun n => (powerPulse_integrable β r n).integrableOn) hnorm]
  exact powerPulse_geometric_tail ht hq hF hle hzero

private theorem powerPulse_sum_holder {r α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 1 ≤ r / α) (x y : ℝ) :
    |(∑' n, powerPulse (r / α) r n x) - (∑' n, powerPulse (r / α) r n y)| ≤
      (2 * 8 ^ α) * |x - y| ^ α := by
  classical
  let W := powerPulse (r / α) r
  have hpoint (z : ℝ) : ∃ j : ℕ, ∀ k ≠ j, W k z = 0 := by
    by_cases h : ∃ j, W j z ≠ 0
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun k hk => not_not.mp fun hnk => hk (dyadicTent_no_overlap hβ hnk hj)⟩
    · push Not at h
      exact ⟨0, fun k _ => h k⟩
  have hbound (j : ℕ) : |W j x - W j y| ≤ 8 ^ α * |x - y| ^ α :=
    dyadicTent_holder (center_pos j) hα hα1 x y
  obtain ⟨j, hj⟩ := hpoint x
  obtain ⟨k, hk⟩ := hpoint y
  change |(∑' n, W n x) - (∑' n, W n y)| ≤ _
  rw [tsum_eq_single j hj, tsum_eq_single k hk]
  rcases eq_or_ne j k with rfl | hne
  · exact (hbound j).trans (by linarith [show 0 ≤ 8 ^ α * |x - y| ^ α by positivity])
  · have hsplit : W j x - W k y = (W j x - W j y) + (W k x - W k y) := by
      rw [hj k hne.symm, hk j hne, sub_zero, zero_sub]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add (hbound j) (hbound k)).trans_eq (by ring))

private theorem ordered_rpow_holder {α x y : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hy : 0 ≤ y) (hxy : y ≤ x) : x ^ α - y ^ α ≤ (x - y) ^ α := by
  have h := Real.rpow_add_le_add_rpow hy (sub_nonneg.mpr hxy) hα hα1
  rw [show y + (x - y) = x by ring] at h
  linarith

private theorem baseline_rpow_holder {α r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 1 ≤ r / α) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |x ^ r - y ^ r| ≤ (r / α) * |x - y| ^ α := by
  let β := r / α
  have hβα : α * β = r := by
    dsimp [β]
    rw [mul_comm α, div_mul_cancel₀ r hα.ne']
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hordered (u v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hvu : v < u) :
      u ^ r - v ^ r ≤ β * (u - v) ^ α := by
    have hs : v ^ α < u ^ α := Real.rpow_lt_rpow hv.1 hvu hα
    have hu1 : u ^ α ≤ 1 := Real.rpow_le_one hu.1 hu.2 hα.le
    have hv0 : 0 ≤ v ^ α := Real.rpow_nonneg hv.1 _
    obtain ⟨z, hz, hsec⟩ := exists_hasDerivAt_eq_slope
      (fun z : ℝ => z ^ β) (fun z : ℝ => β * z ^ (β - 1)) hs
      ((Real.continuous_rpow_const hβ0).continuousOn)
      (fun z hz => Real.hasDerivAt_rpow_const (Or.inl (hv0.trans_lt hz.1).ne'))
    have hz1 : z ≤ 1 := hz.2.le.trans hu1
    have hz0 : 0 ≤ z := hv0.trans hz.1.le
    have hder : β * z ^ (β - 1) ≤ β :=
      mul_le_of_le_one_right hβ0 (Real.rpow_le_one hz0 hz1 (sub_nonneg.mpr hβ))
    have hratio : ((u ^ α) ^ β - (v ^ α) ^ β) / (u ^ α - v ^ α) ≤ β := hsec ▸ hder
    have hdiff := (div_le_iff₀ (sub_pos.mpr hs)).1 hratio
    rw [← Real.rpow_mul hu.1, ← Real.rpow_mul hv.1, hβα] at hdiff
    exact hdiff.trans (mul_le_mul_of_nonneg_left
      (ordered_rpow_holder hα.le hα1 hv.1 hvu.le) hβ0)
  have hr : 0 ≤ r := by rw [← hβα]; positivity
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy.1 hlt.le hr)),
      abs_of_pos (sub_pos.mpr hlt)]
    exact hordered x y hx hy hlt
  · rw [sub_self, abs_zero]
    positivity
  · rw [abs_sub_comm (x ^ r), abs_sub_comm x]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx.1 hgt.le hr)),
      abs_of_pos (sub_pos.mpr hgt)]
    exact hordered y x hy hx hgt

/-- The critical big-O primitive error allows distinct normalized density limits. -/
theorem power_primitive_sharpness {α p c : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hp : 1 + α < p) (hc : 0 < c) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ (∀ t > 0, 0 < g t) ∧
      (∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |g x - g y| ≤ M * |x - y| ^ α) ∧
      ((fun t : ℝ => (∫ x in (0 : ℝ)..t, g x) - c * t ^ p) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ => t ^ ((p - 1) + (p - 1) / α))) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, g x) / t ^ p) (𝓝[>] 0) (𝓝 c) ∧
      ∀ a : ℝ, ¬ Tendsto (fun t : ℝ => g t / t ^ (p - 1)) (𝓝[>] 0) (𝓝 a) := by
  let r := p - 1
  let β := r / α
  let q := r + β
  let S := fun x : ℝ => ∑' n, powerPulse β r n x
  let base := fun x : ℝ => p * c * (max x 0) ^ r
  let g := fun x : ℝ => base x + S x
  let E := fun t : ℝ => ∫ x in (0 : ℝ)..t, S x
  have hp0 : 0 < p := by linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hβ : 1 < β := by
    dsimp [β, r]
    rw [lt_div_iff₀ hα, one_mul]
    linarith
  have hqp : p < q := by dsimp [q, r]; linarith
  have hq : 0 < q := hp0.trans hqp
  have hS : Continuous S := powerPulse_sum_continuous hr
  have hS0 (x : ℝ) : 0 ≤ S x := tsum_nonneg fun n => (powerPulse_range β r n x).1
  have hbase : Continuous base := by
    unfold base
    exact continuous_const.mul
      ((Real.continuous_rpow_const hr.le).comp (continuous_id.max continuous_const))
  have hbaseeq {x : ℝ} (hx : 0 ≤ x) : base x = p * c * x ^ r := by
    simp [base, max_eq_left hx]
  have hE (t : ℝ) (ht : 0 < t) :
      (∫ x in 0..t, g x) - c * t ^ p = E t := by
    have hB : (∫ x in 0..t, base x) = c * t ^ p := by
      rw [intervalIntegral.integral_congr
        (g := fun x => p * c * x ^ r) (fun x hx => hbaseeq ((uIcc_of_le ht.le ▸ hx).1)),
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < r))]
      have hrp : r + 1 = p := by dsimp [r]; ring
      rw [hrp, Real.zero_rpow hp0.ne', sub_zero]
      field_simp
    unfold g E
    rw [intervalIntegral.integral_add (hbase.intervalIntegrable _ _) (hS.intervalIntegrable _ _),
      hB]
    ring
  have hE0 {t : ℝ} (ht : 0 < t) : 0 ≤ E t :=
    intervalIntegral.integral_nonneg ht.le (fun x _ => hS0 x)
  let C := (8 / 7 : ℝ) ^ q / 4 * (1 - (1 / 2 : ℝ) ^ q)⁻¹
  have hEbound {t : ℝ} (ht : 0 < t) : E t ≤ C * t ^ q := by
    unfold C
    convert powerPulse_primitive_bound hβ.le hr ht using 1
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8 / 7) ht.le]
    ring
  have hg0 : g 0 = 0 := by
    have hzero (n : ℕ) : powerPulse β r n 0 = 0 := by
      apply scaledTent_zero (powerWidth_pos β n)
      intro hn
      linarith [hn.1, powerWidth_le hβ.le n, center_pos n]
    simp [g, base, S, Real.zero_rpow hr.ne', hzero]
  refine ⟨g, hbase.add hS, hg0, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    dsimp [g]
    rw [hbaseeq ht.le]
    exact add_pos_of_pos_of_nonneg (by positivity) (hS0 t)
  · refine ⟨p * c * β + 2 * 8 ^ α, ?_⟩
    intro x hx y hy
    dsimp [g]
    rw [hbaseeq hx.1, hbaseeq hy.1,
      show p * c * x ^ r + S x - (p * c * y ^ r + S y) =
        p * c * (x ^ r - y ^ r) + (S x - S y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg hp0.le hc.le), add_mul]
    apply add_le_add _ (powerPulse_sum_holder hα hα1 hβ.le x y)
    calc
      _ ≤ p * c * (β * |x - y| ^ α) :=
        mul_le_mul_of_nonneg_left (baseline_rpow_holder hα hα1 hβ.le hx hy)
          (mul_nonneg hp0.le hc.le)
      _ = _ := by ring
  · refine isBigO_iff.2 ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hE t ht, Real.norm_of_nonneg (hE0 ht), Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact hEbound ht
  · have hpow : Tendsto (fun t : ℝ => t ^ (q - p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have htend : Tendsto (fun t : ℝ => t ^ (q - p)) (𝓝 (0 : ℝ))
          (𝓝 ((0 : ℝ) ^ (q - p))) :=
        (Real.continuous_rpow_const (sub_nonneg.mpr hqp.le)).continuousAt.tendsto
      simpa only [Real.zero_rpow (sub_pos.mpr hqp).ne'] using
        htend.mono_left nhdsWithin_le_nhds
    have haux : Tendsto (fun t : ℝ => E t / t ^ p) (𝓝[>] 0) (𝓝 0) := by
      apply squeeze_zero' ?_ ?_ (by simpa using hpow.const_mul C)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact div_nonneg (hE0 ht) (Real.rpow_nonneg ht.le _)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        apply (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).2
        rw [mul_assoc, ← Real.rpow_add ht, sub_add_cancel]
        exact hEbound ht
    have hplus : Tendsto (fun t : ℝ => c + E t / t ^ p) (𝓝[>] 0) (𝓝 c) := by
      simpa only [add_zero] using (tendsto_const_nhds.add haux :
        Tendsto (fun t : ℝ => c + E t / t ^ p) (𝓝[>] 0) (𝓝 (c + 0)))
    refine hplus.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← hE t ht]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos ht p)]
    ring
  · intro a ha
    change Tendsto (fun t : ℝ => g t / t ^ r) (𝓝[>] 0) (𝓝 a) at ha
    let m := fun n : ℕ => 3 / 4 * center n
    have hm0 (n : ℕ) : 0 < m n := mul_pos (by norm_num) (center_pos n)
    have hm : Tendsto m atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hm0⟩
      simpa only [mul_zero, m] using
        (tendsto_center_right.mono_right nhdsWithin_le_nhds).const_mul (3 / 4 : ℝ)
    have hpeak (n : ℕ) : g (center n) / center n ^ r = p * c + 1 := by
      dsimp [g]
      rw [hbaseeq (center_pos n).le, show S (center n) = center n ^ r from powerPulse_sum_center hβ.le r n]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (center_pos n) r)]
    have hgap (n : ℕ) : g (m n) / m n ^ r = p * c := by
      dsimp [g]
      rw [hbaseeq (hm0 n).le, show S (m n) = 0 from powerPulse_sum_gap hβ.le r n, add_zero]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (hm0 n) r)]
    have hpeak' : Tendsto (fun n : ℕ => g (center n) / center n ^ r) atTop (𝓝 (p * c + 1)) :=
      tendsto_const_nhds.congr fun n => (hpeak n).symm
    have hgap' : Tendsto (fun n : ℕ => g (m n) / m n ^ r) atTop (𝓝 (p * c)) :=
      tendsto_const_nhds.congr fun n => (hgap n).symm
    have epeak := tendsto_nhds_unique (ha.comp tendsto_center_right) hpeak'
    have egap := tendsto_nhds_unique (ha.comp hm) hgap'
    linarith

/-- A symmetric cap realizes the critical big-O error without a normalized curvature limit. -/
theorem quadratic_cutoff_power_bigO_nonconvergence {α p c : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hp : 1 + α < p) (hc : 0 < c) :
    ∃ (f : ℝ → ℝ) (hf : Continuous f), (∀ x, 0 ≤ f x) ∧
      (∃ M : ℝ,
        (∀ x ∈ Icc 0 (1 / 2 : ℝ), ∀ y ∈ Icc 0 (1 / 2 : ℝ),
          |f (-1 + x) - f (-1 + y)| ≤ M * |x - y| ^ α) ∧
        (∀ x ∈ Icc 0 (1 / 2 : ℝ), ∀ y ∈ Icc 0 (1 / 2 : ℝ),
          |f x - f y| ≤ M * |x - y| ^ α)) ∧
      let q := (p - 1) + (p - 1) / α
      ((fun t : ℝ => leftPrimitive f t - c * t ^ p) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ q)) ∧
      ((fun t : ℝ => rightPrimitive f t - c * t ^ p) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ q)) ∧
      Tendsto (fun t : ℝ => leftPrimitive f t / t ^ p) (𝓝[>] 0) (𝓝 c) ∧
      Tendsto (fun t : ℝ => rightPrimitive f t / t ^ p) (𝓝[>] 0) (𝓝 c) ∧
      ContDiffAt ℝ 2 (cutoffEnvelope hf) 1 ∧
      HasDerivAt (deriv (cutoffEnvelope hf)) (baselineBudget f / 2) 1 ∧
      (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ (cutoffEnvelope hf) (1 - s) ∧
        DifferentiableAt ℝ (deriv (cutoffEnvelope hf)) (1 - s)) ∧
      ∀ a : ℝ, ¬ Tendsto
        (fun s : ℝ => (deriv (deriv (cutoffEnvelope hf)) (1 - s) - baselineBudget f / 2) /
          s ^ (p - 1))
        (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨g, hg, hg0, hgpos, ⟨M, hM⟩, hBig, hPrim, hNo⟩ :=
    power_primitive_sharpness hα hα1 hp hc
  let f := symmetricDensity g
  have hf : Continuous f := hg.comp ((continuous_id.add continuous_const).abs.min continuous_id.abs)
  have hn (x : ℝ) : 0 ≤ f x := by
    have hx : 0 ≤ min |x + 1| |x| := le_min (abs_nonneg _) (abs_nonneg _)
    rcases hx.eq_or_lt with hz | hz
    · simpa only [f, symmetricDensity, ← hz, hg0] using (le_refl (0 : ℝ))
    · exact (hgpos _ hz).le
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hLeft : leftPrimitive f =ᶠ[𝓝[>] (0 : ℝ)] rightPrimitive g :=
    hnear.mono fun t ht => (symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).1
  have hRight : rightPrimitive f =ᶠ[𝓝[>] (0 : ℝ)] rightPrimitive g :=
    hnear.mono fun t ht => (symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).2
  have hLocal (s : ℝ) (hs : s ∈ Ioo 0 1) :
      DifferentiableAt ℝ (cutoffEnvelope hf) (1 - s) ∧
      HasDerivAt (deriv (cutoffEnvelope hf)) (baselineBudget f / 2 + g (s / 2) / 2) (1 - s) := by
    let t := s / 2
    have ht : t ∈ Ioo 0 (1 / 2) := by dsimp [t]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hm : leftPrimitive f t = rightPrimitive f t :=
      (symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).1.trans
        (symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).2.symm
    have hL : f (-1 + t) = g t := symmetric_at_left g ⟨ht.1.le, ht.2.le⟩
    have hR : f t = g t := symmetric_at_right g ht.1.le
    have hpos := hgpos t ht.1
    have hsum : t + t = s := by dsimp [t]; ring
    obtain ⟨hfirst, hsecond, _⟩ := curvature_local hf hn hs.1 ht.1 hsum
      (by linarith : -1 + t < t) (by linarith [ht.2] : t < 1) (hR.symm ▸ hpos) hm
    refine ⟨hfirst, ?_⟩
    rw [hL, hR, show t - (-1 + t) = 1 by ring, one_mul,
      show g t + g t = 2 * g t by ring, mul_div_mul_right _ _ hpos.ne'] at hsecond
    exact hsecond
  have hAnchor : ContDiffAt ℝ 2 (cutoffEnvelope hf) 1 ∧
      HasDerivAt (deriv (cutoffEnvelope hf)) (baselineBudget f / 2) 1 := by
    have hzeroR : f 0 = 0 := (symmetric_at_right g le_rfl).trans hg0
    have h := quadratic_cutoff_boundary_smoothness hf.continuousOn (fun x _ => hn x)
      (C := densityCap hf) rfl (r := 0) (B := baselineBudget f)
      ⟨by norm_num, by norm_num⟩ (budget_readout hf hn)
    have hzero : f (-1) * f 0 = 0 := by rw [hzeroR, mul_zero]
    exact ⟨by simpa only [sub_zero, cutoffEnvelope] using h.1.mpr hzero,
      by simpa only [sub_zero, cutoffEnvelope] using h.2 hzero⟩
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  refine ⟨f, hf, hn, ⟨M, ?_, ?_⟩, ?_, ?_, ?_, ?_, hAnchor.1, hAnchor.2, ?_, ?_⟩
  · intro x hx y hy
    rw [show f (-1 + x) = g x from symmetric_at_left g hx,
      show f (-1 + y) = g y from symmetric_at_left g hy]
    exact hM x ⟨hx.1, by linarith [hx.2]⟩ y ⟨hy.1, by linarith [hy.2]⟩
  · intro x hx y hy
    rw [show f x = g x from symmetric_at_right g hx.1,
      show f y = g y from symmetric_at_right g hy.1]
    exact hM x ⟨hx.1, by linarith [hx.2]⟩ y ⟨hy.1, by linarith [hy.2]⟩
  · exact hBig.congr' (hLeft.symm.mono fun t ht => congrArg (fun z : ℝ => z - c * t ^ p) ht)
      EventuallyEq.rfl
  · exact hBig.congr' (hRight.symm.mono fun t ht => congrArg (fun z : ℝ => z - c * t ^ p) ht)
      EventuallyEq.rfl
  · exact hPrim.congr' (hLeft.symm.mono fun t ht => congrArg (fun z : ℝ => z / t ^ p) ht)
  · exact hPrim.congr' (hRight.symm.mono fun t ht => congrArg (fun z : ℝ => z / t ^ p) ht)
  · exact hsmall.mono fun s hs => ⟨(hLocal s hs).1, (hLocal s hs).2.differentiableAt⟩
  · intro a ha
    have hdouble : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa only [mul_zero, id_eq] using
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul (2 : ℝ)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        show 0 < 2 * t
        positivity
    apply hNo (2 ^ p * a)
    refine ((ha.comp hdouble).const_mul ((2 : ℝ) ^ p)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hst : (2 : ℝ) * t ∈ Ioo 0 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hhalf : 2 * t / 2 = t := by ring
    change (2 : ℝ) ^ p * ((deriv (deriv (cutoffEnvelope hf)) (1 - 2 * t) -
      baselineBudget f / 2) / (2 * t) ^ (p - 1)) = _
    rw [(hLocal (2 * t) hst).2.deriv, add_sub_cancel_left, hhalf,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.1.le]
    have hcoeff : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
      calc
        _ = (2 : ℝ) ^ (p - 1 + 1) := by rw [sub_add_cancel]
        _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hcoeff]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p - 1)),
      ne_of_gt (Real.rpow_pos_of_pos ht.1 (p - 1))]

end CostTransport.CutoffEnvelope
