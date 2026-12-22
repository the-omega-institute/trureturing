/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/DyadicHolderCurvaturePulseProfile
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/DyadicHolderCurvaturePulseProfile
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Realize a prescribed curvature cluster interval by a Hölder incoming profile. -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dyadic pulses with a uniform pairwise Hölder estimate and controlled primitive. -/

open Filter Function MeasureTheory Set
open scoped NNReal Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem holder_disjoint_tsum {W : ℕ → ℝ → ℝ} {s : Set ℝ} {α C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ k x, x ∈ s → ∀ y, y ∈ s → |W k x - W k y| ≤ C * |x - y| ^ α)
    (hdisj : ∀ x ∈ s, ∀ j k : ℕ, W j x ≠ 0 → W k x ≠ 0 → j = k) :
    ∀ x ∈ s, ∀ y ∈ s, |(∑' j, W j x) - (∑' j, W j y)| ≤ (C + C) * |x - y| ^ α := by
  classical
  have hpoint (x : ℝ) (hx : x ∈ s) : ∃ j : ℕ, ∀ k ≠ j, W k x = 0 := by
    by_cases h : ∃ j, W j x ≠ 0
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun k hk => by
        by_contra hnk
        exact hk (hdisj x hx k j hnk hj)⟩
    · push Not at h
      exact ⟨0, fun k _ => h k⟩
  intro x hx y hy
  obtain ⟨j, hj⟩ := hpoint x hx
  obtain ⟨k, hk⟩ := hpoint y hy
  rw [tsum_eq_single j hj, tsum_eq_single k hk]
  rw [add_mul]
  rcases eq_or_ne j k with rfl | hne
  · exact (hW j x hx y hy).trans (le_add_of_nonneg_right (by positivity))
  · have heq : W j x - W k y = (W j x - W j y) + (W k x - W k y) := by
      rw [hj k hne.symm, hk j hne, sub_zero, zero_sub]
      ring
    rw [heq]
    exact (abs_add_le (W j x - W j y) (W k x - W k y)).trans
      (add_le_add (hW j x hx y hy) (hW k x hx y hy))

noncomputable section

private def pulseTent (a w t : ℝ) : ℝ :=
  max (1 - |t - a| / w) 0

private theorem pulse_tent_bound (a : ℝ) {w : ℝ} (hw : 0 < w) (t : ℝ) :
    0 ≤ pulseTent a w t ∧ pulseTent a w t ≤ 1 := by
  change 0 ≤ max _ 0 ∧ max _ 0 ≤ 1
  exact ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hw.le)) zero_le_one⟩

private theorem pulse_tent_slope (a : ℝ) {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    |pulseTent a w x - pulseTent a w y| ≤ |x - y| / w := by
  unfold pulseTent
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - |x - a| / w - (1 - |y - a| / w) = (|y - a| - |x - a|) / w by ring,
    abs_div, abs_of_pos hw]
  apply div_le_div_of_nonneg_right _ hw.le
  convert abs_abs_sub_abs_le_abs_sub (y - a) (x - a) using 1
  rw [show y - a - (x - a) = y - x by ring, abs_sub_comm]

private theorem pulse_tent_zero {a w t : ℝ} (hw : 0 < w)
    (ht : t ∉ Icc (a - w) (a + w)) : pulseTent a w t = 0 := by
  apply max_eq_right
  rw [sub_nonpos, le_div_iff₀ hw, one_mul]
  by_contra! ha
  rw [abs_lt] at ha
  exact ht ⟨by linarith [ha.1], by linarith [ha.2]⟩

private theorem pulse_weighted_holder {a w α : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hsmall : w ≤ a / 8) (hα : 0 < α) (hα1 : α ≤ 1)
    (hwidth : a = (8 : ℝ) ^ α * w ^ α) (d x y : ℝ) :
    |4 * d * x * pulseTent a w x - 4 * d * y * pulseTent a w y| ≤
      16 * |d| * (8 : ℝ) ^ α * |x - y| ^ α := by
  let W := fun t : ℝ => 4 * d * t * pulseTent a w t
  change |W x - W y| ≤ _
  have hnear {t : ℝ} (ht : t ∈ Icc (a - w) (a + w)) : |t| ≤ 2 * a := by
    obtain ⟨h1, h2⟩ := ht
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hmax (t : ℝ) : |W t| ≤ 8 * |d| * a := by
    by_cases ht : t ∈ Icc (a - w) (a + w)
    · simp only [W, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (pulse_tent_bound a hw t).1]
      calc
        4 * |d| * |t| * pulseTent a w t ≤ 4 * |d| * (2 * a) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hnear ht) (by positivity))
            (pulse_tent_bound a hw t).2 (pulse_tent_bound a hw t).1 (by positivity)
        _ = _ := by ring
    · simp [W, pulse_tent_zero hw ht]
      positivity
  have hdiff : |W x - W y| ≤ 16 * |d| * a := by
    calc
      |W x - W y| ≤ |W x| + |W y| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (W x) 0 (W y)
      _ ≤ 8 * |d| * a + 8 * |d| * a := add_le_add (hmax x) (hmax y)
      _ = _ := by ring
  have slopeNear {x y : ℝ} (hx : x ∈ Icc (a - w) (a + w)) :
      |W x - W y| ≤ 16 * |d| * a * (|x - y| / w) := by
    have hid : W x - W y =
        4 * d * (x * (pulseTent a w x - pulseTent a w y) + (x - y) * pulseTent a w y) := by
      dsimp [W]
      ring
    rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hb : |x * (pulseTent a w x - pulseTent a w y) + (x - y) * pulseTent a w y|
        ≤ (2 * a) * (|x - y| / w) + |x - y| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pulse_tent_bound a hw y).1]
      apply add_le_add
      · exact mul_le_mul (hnear hx) (pulse_tent_slope a hw x y) (abs_nonneg _) (by positivity)
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (pulse_tent_bound a hw y).2 (abs_nonneg _)
    have hdx : |x - y| ≤ 2 * a * (|x - y| / w) := by
      rw [← mul_div_assoc, le_div_iff₀ hw]
      nlinarith [mul_nonneg (abs_nonneg (x - y)) (show 0 ≤ 2 * a - w by linarith)]
    calc
      _ ≤ 4 * |d| * ((2 * a) * (|x - y| / w) + |x - y|) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ 4 * |d| * ((2 * a) * (|x - y| / w) + 2 * a * (|x - y| / w)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hdx _) (by positivity)
      _ = _ := by ring
  have hslope : |W x - W y| ≤ 16 * |d| * a * (|x - y| / w) := by
    by_cases hx : x ∈ Icc (a - w) (a + w)
    · exact slopeNear hx
    · by_cases hy : y ∈ Icc (a - w) (a + w)
      · simpa only [abs_sub_comm y x, abs_sub_comm (W y) (W x)] using slopeNear hy (y := x)
      · simp [W, pulse_tent_zero hw hx, pulse_tent_zero hw hy]
        positivity
  let z := |x - y| / w
  have hz : 0 ≤ z := div_nonneg (abs_nonneg _) hw.le
  have hbound : |W x - W y| ≤ 16 * |d| * a * z ^ α := by
    by_cases hle : z ≤ 1
    · refine hslope.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hz hle hα.le hα1
    · have hzpow := Real.one_le_rpow (le_of_not_ge hle) hα.le
      exact hdiff.trans (le_mul_of_one_le_right (by positivity) hzpow)
  calc
    |W x - W y| ≤ 16 * |d| * a * z ^ α := hbound
    _ = _ := by
      dsimp [z]
      rw [Real.div_rpow (abs_nonneg _) hw.le, hwidth]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hw α)]

private theorem pulse_width_parameters {a α : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hα1 : α < 1) :
    let w := a ^ α⁻¹ / 8
    0 < w ∧ w ≤ a / 8 ∧ a = (8 : ℝ) ^ α * w ^ α := by
  dsimp only
  have hβ : 1 ≤ α⁻¹ := by
    rw [← one_div, le_div_iff₀ hα, one_mul]
    exact hα1.le
  refine ⟨div_pos (Real.rpow_pos_of_pos ha _) (by norm_num),
    div_le_div_of_nonneg_right ?_ (by norm_num), ?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha ha1 hβ
  · rw [Real.div_rpow (Real.rpow_nonneg ha.le _) (by norm_num), ← Real.rpow_mul ha.le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) α)]

private def pulseScale (n : ℕ) : ℝ := (1 / 8) * (1 / 2) ^ n

private theorem pulseScale_pos (n : ℕ) : 0 < pulseScale n := by
  unfold pulseScale
  positivity

private theorem pulseScale_le_one (n : ℕ) : pulseScale n ≤ 1 := by
  unfold pulseScale
  calc
    (1 / 8 : ℝ) * (1 / 2) ^ n ≤ (1 / 8 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ ≤ 1 := by norm_num

private theorem pulseScale_add (j k : ℕ) : pulseScale (j + k) = pulseScale k * (1 / 2) ^ j := by
  simp only [pulseScale, pow_add]
  ring

private theorem pulseScale_square_add (j k : ℕ) :
    pulseScale (j + k) ^ 2 = pulseScale k ^ 2 * (1 / 4 : ℝ) ^ j := by
  rw [pulseScale_add, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem summable_pulseScale_square : Summable (fun k : ℕ => pulseScale k ^ 2) := by
  have h := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
    (pulseScale 0 ^ 2)
  simpa only [← pulseScale_square_add, add_zero] using h

set_option maxHeartbeats 600000 in

private theorem pulse_geometric_tail {F : ℕ → ℝ} {t γ M : ℝ}
    (ht : 0 < t) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hF : ∀ n, 0 ≤ F n)
    (hbound : ∀ n, F n ≤ M * pulseScale n ^ 2 * pulseScale n ^ γ)
    (hz : ∀ n, (8 / 7) * t < pulseScale n → F n = 0) :
    (∑' n, F n) ≤ M * (4 / 3) * ((8 / 7) * t) ^ 2 * ((8 / 7) * t) ^ γ := by
  classical
  have hFsum : Summable F := by
    refine (summable_pulseScale_square.mul_left M).of_norm_bounded fun n => ?_
    rw [Real.norm_of_nonneg (hF n)]
    exact (hbound n).trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (pulseScale_pos n).le (pulseScale_le_one n) hγ))
  have hl : Tendsto pulseScale atTop (𝓝 0) := by
    unfold pulseScale
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 8 : ℝ)
  have hN : ∃ n : ℕ, pulseScale n ≤ (8 / 7) * t := by
    obtain ⟨n, hn⟩ := (hl.eventually (eventually_lt_nhds (by positivity :
      (0 : ℝ) < (8 / 7) * t))).exists
    exact ⟨n, hn.le⟩
  let N := Nat.find hN
  have hNs : pulseScale N ≤ (8 / 7) * t := Nat.find_spec hN
  have hzN (n : ℕ) (hn : n < N) : F n = 0 :=
    hz n (lt_of_not_ge (Nat.find_min hN hn))
  have hbase (j : ℕ) : pulseScale (j + N) ≤ (8 / 7) * t := by
    rw [pulseScale_add]
    exact (mul_le_of_le_one_right (pulseScale_pos N).le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hNs
  rw [← hFsum.sum_add_tsum_nat_add N,
    Finset.sum_eq_zero (fun k hk => hzN k (Finset.mem_range.mp hk)), zero_add]
  have htail : Summable (fun k : ℕ => (M * (((8 / 7) * t) ^ γ)) * pulseScale (k + N) ^ 2) :=
    (summable_nat_add_iff N).2 (summable_pulseScale_square.mul_left _)
  calc
    ∑' j, F (j + N) ≤ ∑' j : ℕ, (M * (((8 / 7) * t) ^ γ)) * pulseScale (j + N) ^ 2 := by
      apply ((summable_nat_add_iff N).2 hFsum).tsum_le_tsum _ htail
      intro j
      refine (hbound (j + N)).trans ?_
      calc
        _ ≤ M * pulseScale (j + N) ^ 2 * (((8 / 7) * t) ^ γ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (pulseScale_pos _).le (hbase j) hγ) (by positivity)
        _ = _ := by ring
    _ = M * (4 / 3) * pulseScale N ^ 2 * ((8 / 7) * t) ^ γ := by
      simp_rw [pulseScale_square_add, ← mul_assoc, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)]
      ring
    _ ≤ _ := by
      gcongr
      exact (pulseScale_pos N).le

namespace DyadicHolderPulse

variable (width : ℕ → ℝ)
variable (hwidth : ∀ n, 0 < width n ∧ width n ≤ pulseScale n / 8)

private def pulseLeft (n : ℕ) : ℝ := pulseScale n - width n
private def pulseRight (n : ℕ) : ℝ := pulseScale n + width n
private def pulse (n : ℕ) (x : ℝ) : ℝ := pulseTent (pulseScale n) (width n) x

include hwidth in
private theorem left_lower (n : ℕ) : 7 / 8 * pulseScale n ≤ pulseLeft width n := by
  have hn := (hwidth n).2
  dsimp [pulseLeft]
  linarith

include hwidth in
private theorem right_upper (n : ℕ) : pulseRight width n ≤ 9 / 8 * pulseScale n := by
  have hn := (hwidth n).2
  dsimp [pulseRight]
  linarith

private theorem scale_succ (n : ℕ) : pulseScale (n + 1) = pulseScale n / 2 := by
  unfold pulseScale
  rw [pow_succ]
  ring

private theorem scale_antitone : Antitone pulseScale := by
  apply antitone_nat_of_succ_le
  intro k
  rw [scale_succ]
  linarith [pulseScale_pos k]

include hwidth in
private theorem separated {j k : ℕ} (hjk : j < k) :
    pulseRight width k < pulseLeft width j := by
  have h := scale_antitone hjk
  rw [scale_succ] at h
  linarith [left_lower width hwidth j, right_upper width hwidth k, pulseScale_pos j]

include hwidth in
private theorem disjoint_intervals :
    Pairwise (Disjoint on fun n : ℕ => Icc (pulseLeft width n) (pulseRight width n)) := by
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact disjoint_left.2 fun _ hj hk =>
      (separated width hwidth h).not_ge (hj.1.trans hk.2)
  · exact disjoint_left.2 fun _ hj hk =>
      (separated width hwidth h).not_ge (hk.1.trans hj.2)

include hwidth in
private theorem pulse_zero_other {j k : ℕ} {x : ℝ} (hjk : j ≠ k)
    (hx : x ∈ Icc (pulseLeft width k) (pulseRight width k)) : pulse width j x = 0 := by
  apply pulse_tent_zero (hwidth j).1
  intro hj
  exact disjoint_left.mp (disjoint_intervals width hwidth hjk) hj hx

private def target (l u : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then u else l + (1 / 4 - l) / ((n : ℝ) + 2)

private def amplitude (l u : ℝ) (n : ℕ) : ℝ := target l u n - 1 / 4

private def kappa (l u x : ℝ) : ℝ := 1 / 4 + ∑' n : ℕ, amplitude l u n * pulse width n x

private def weighted (d : ℝ) (n : ℕ) (x : ℝ) : ℝ := 4 * d * x * pulse width n x

private def density (l u x : ℝ) : ℝ := x + ∑' n : ℕ, weighted width (amplitude l u n) n x

private theorem target_mem {l u : ℝ} (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) (n : ℕ) :
    target l u n ∈ Icc l u := by
  unfold target
  split
  · exact ⟨hl.trans hu, le_rfl⟩
  · have hp : 0 ≤ (1 / 4 - l) / ((n : ℝ) + 2) := div_nonneg (sub_nonneg.mpr hl) (by positivity)
    have hn : (1 / 4 - l) / ((n : ℝ) + 2) ≤ 1 / 4 - l :=
      div_le_self (sub_nonneg.mpr hl) (by exact_mod_cast (show 1 ≤ n + 2 by omega))
    exact ⟨by linarith, by linarith⟩

private theorem target_pos {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u)
    (n : ℕ) : 0 < target l u n := by
  unfold target
  split
  · linarith
  · by_cases hp : 0 < l
    · exact add_pos_of_pos_of_nonneg hp (div_nonneg (sub_nonneg.mpr hl) (by positivity))
    · have he : l = 0 := le_antisymm (le_of_not_gt hp) hl0
      rw [he]
      positivity

private theorem amplitude_bound {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u)
    (n : ℕ) : |amplitude l u n| ≤ u := by
  have hh := target_mem hl hu n
  unfold amplitude
  exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

include hwidth in
private theorem kappa_on {l u x : ℝ} {n : ℕ} (hx : x ∈ Icc (pulseLeft width n) (pulseRight width n)) :
    kappa width l u x = (1 - pulse width n x) * (1 / 4) + pulse width n x * target l u n := by
  unfold kappa
  rw [tsum_eq_single n]
  · unfold amplitude
    ring
  · intro j hj
    rw [pulse_zero_other width hwidth hj hx, mul_zero]

include hwidth in
private theorem kappa_off {l u x : ℝ} (hx : ∀ n, x ∉ Icc (pulseLeft width n) (pulseRight width n)) :
    kappa width l u x = 1 / 4 := by
  unfold kappa
  rw [show (fun n : ℕ => amplitude l u n * pulse width n x) = 0 by
    funext n
    simp [pulse, pulse_tent_zero (hwidth n).1 (hx n)]]
  change 1 / 4 + (∑' _ : ℕ, (0 : ℝ)) = 1 / 4
  simp

include hwidth in
private theorem kappa_mem {l u : ℝ} (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) (x : ℝ) :
    kappa width l u x ∈ Icc l u := by
  by_cases h : ∃ n, x ∈ Icc (pulseLeft width n) (pulseRight width n)
  · obtain ⟨n, hn⟩ := h
    rw [kappa_on width hwidth hn]
    obtain ⟨h0,h1⟩ := pulse_tent_bound (pulseScale n) (hwidth n).1 x
    change 0 ≤ pulse width n x at h0
    change pulse width n x ≤ 1 at h1
    have hm := target_mem hl hu n
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hl),
        mul_nonneg h0 (sub_nonneg.mpr hm.1)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hu),
        mul_nonneg h0 (sub_nonneg.mpr hm.2)]
  · rw [kappa_off width hwidth (fun n hn => h ⟨n, hn⟩)]
    exact ⟨hl, hu⟩

include hwidth in
private theorem kappa_pos {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) (x : ℝ) :
    0 < kappa width l u x := by
  by_cases h : ∃ n, x ∈ Icc (pulseLeft width n) (pulseRight width n)
  · obtain ⟨n, hn⟩ := h
    rw [kappa_on width hwidth hn]
    obtain ⟨h0,h1⟩ := pulse_tent_bound (pulseScale n) (hwidth n).1 x
    change 0 ≤ pulse width n x at h0
    change pulse width n x ≤ 1 at h1
    by_cases hz : pulse width n x = 0
    · simp [hz]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) (by norm_num))
        (mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) (target_pos hl0 hl hu n))
  · rw [kappa_off width hwidth (fun n hn => h ⟨n, hn⟩)]
    norm_num

include hwidth in
private theorem kappa_center (l u : ℝ) (n : ℕ) : kappa width l u (pulseScale n) = target l u n := by
  rw [kappa_on width hwidth (n := n) (by
    exact ⟨by dsimp [pulseLeft]; linarith [(hwidth n).1],
      by dsimp [pulseRight]; linarith [(hwidth n).1]⟩)]
  simp [pulse, pulseTent]

private theorem density_eq (l u x : ℝ) : density width l u x = 4 * x * kappa width l u x := by
  unfold density kappa weighted
  have he : (fun n : ℕ => 4 * amplitude l u n * x * pulse width n x) =
      fun n : ℕ => (4 * x) * (amplitude l u n * pulse width n x) := by
    funext n
    ring
  rw [he, tsum_mul_left]
  ring

end DyadicHolderPulse

namespace DyadicHolderPulse

variable (width : ℕ → ℝ)
variable (hwidth : ∀ n, 0 < width n ∧ width n ≤ pulseScale n / 8)

private theorem weighted_continuous (d : ℝ) (n : ℕ) : Continuous (weighted width d n) := by
  unfold weighted pulse pulseTent
  fun_prop

include hwidth in
private theorem weighted_support (d : ℝ) (n : ℕ) :
    support (weighted width d n) ⊆ Icc (pulseLeft width n) (pulseRight width n) := by
  intro x hx
  by_contra h
  exact hx (by simp [weighted, pulse, pulse_tent_zero (hwidth n).1 h])

include hwidth in
private theorem weighted_norm (d : ℝ) (n : ℕ) (x : ℝ) :
    ‖weighted width d n x‖ ≤ 8 * |d| * pulseScale n := by
  by_cases hx : x ∈ Icc (pulseLeft width n) (pulseRight width n)
  · have hxpos : 0 < x := by
      have h := (left_lower width hwidth n).trans hx.1
      linarith [pulseScale_pos n]
    have hxbound : x ≤ 2 * pulseScale n := by
      have h := hx.2.trans (right_upper width hwidth n)
      linarith [pulseScale_pos n]
    obtain ⟨h0, h1⟩ := pulse_tent_bound (pulseScale n) (hwidth n).1 x
    change 0 ≤ pulse width n x at h0
    change pulse width n x ≤ 1 at h1
    simp only [weighted, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_pos hxpos, abs_of_nonneg h0]
    calc
      _ ≤ 4 * |d| * (2 * pulseScale n) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxbound (by positivity)) h1 h0
          (by have := pulseScale_pos n; positivity)
      _ = _ := by ring
  · have hz : weighted width d n x = 0 := by
      simp [weighted, pulse, pulse_tent_zero (hwidth n).1 hx]
    rw [hz, norm_zero]
    have := pulseScale_pos n
    positivity

private theorem summable_scale : Summable pulseScale := by
  unfold pulseScale
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _

include hwidth in
private theorem density_continuous {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) :
    Continuous (density width l u) := by
  apply continuous_id.add
  apply continuous_tsum (fun n => weighted_continuous width _ n) (summable_scale.mul_left (8 * u))
  intro n x
  exact (weighted_norm width hwidth _ n x).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (amplitude_bound hl0 hl hu n) (by norm_num))
      (pulseScale_pos n).le)

include hwidth in
private theorem continuousOn_kappa {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) :
    ContinuousOn (kappa width l u) (Ioi 0) := by
  apply ((density_continuous width hwidth hl0 hl hu).continuousOn.div
    (show ContinuousOn (fun x : ℝ => 4 * x) (Ioi 0) by fun_prop)
    (fun x (hx : 0 < x) => by positivity)).congr
  intro x (hx : 0 < x)
  change kappa width l u x = density width l u x / (4 * x)
  rw [density_eq]
  field_simp

private theorem scale_tendsto_right : Tendsto pulseScale atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall pulseScale_pos⟩
  unfold pulseScale
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 8 : ℝ)

include hwidth in
private theorem kappa_cluster {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) :
    {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (kappa width l u)} = Icc l u := by
  have hh (j : ℕ) : kappa width l u (pulseScale (2 * j)) = u := by
    rw [kappa_center width hwidth]
    simp [target]
  have hlo (j : ℕ) : kappa width l u (pulseScale (2 * j + 1)) =
      l + (1 / 4 - l) / (((2 * j + 1 : ℕ) : ℝ) + 2) := by
    rw [kappa_center width hwidth]
    simp [target]
  have heven : Tendsto (fun j : ℕ => 2 * j) atTop atTop :=
    tendsto_atTop_mono (fun j => by dsimp [id]; omega) tendsto_id
  have hodd : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by dsimp [id]; omega) tendsto_id
  have hdenom : Tendsto (fun j : ℕ => (((2 * j + 1 : ℕ) : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop.comp hodd)
  have hL0 : Tendsto (fun j : ℕ => kappa width l u (pulseScale (2 * j + 1))) atTop (𝓝 l) := by
    have h := hdenom.const_div_atTop (1 / 4 - l)
    simpa only [← hlo, add_zero] using h.const_add l
  have hU0 : Tendsto (fun j : ℕ => kappa width l u (pulseScale (2 * j))) atTop (𝓝 u) := by
    simpa only [hh] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u))
  have hL : MapClusterPt l (𝓝[>] (0 : ℝ)) (kappa width l u) :=
    MapClusterPt.of_comp (scale_tendsto_right.comp hodd) hL0.mapClusterPt
  have hU : MapClusterPt u (𝓝[>] (0 : ℝ)) (kappa width l u) :=
    MapClusterPt.of_comp (scale_tendsto_right.comp heven) hU0.mapClusterPt
  have hb (z : ℝ) : MapClusterPt z (𝓝[>] (0 : ℝ)) (kappa width l u) ↔
      ∀ b > 0, z ∈ closure (kappa width l u '' Ioo 0 b) :=
    ((nhdsGT_basis (0 : ℝ)).map (kappa width l u)).clusterPt_iff_forall_mem_closure
  ext z
  change MapClusterPt z (𝓝[>] (0 : ℝ)) (kappa width l u) ↔ z ∈ Icc l u
  constructor
  · intro hz
    exact isClosed_Icc.mem_of_mapClusterPt hz (.of_forall (kappa_mem width hwidth hl hu))
  · intro hz
    exact (hb z).mpr fun b hb0 => by
      have hpre : IsPreconnected (closure (kappa width l u '' Ioo 0 b)) :=
        (isPreconnected_Ioo.image _
          ((continuousOn_kappa width hwidth hl0 hl hu).mono Ioo_subset_Ioi_self)).closure
      exact hpre.ordConnected.out ((hb l).mp hL b hb0) ((hb u).mp hU b hb0) hz

end DyadicHolderPulse

namespace DyadicHolderPulse

variable (width : ℕ → ℝ)
variable (hwidth : ∀ n, 0 < width n ∧ width n ≤ pulseScale n / 8)

include hwidth in
private theorem weighted_integrable (d : ℝ) (n : ℕ) : Integrable (weighted width d n) := by
  exact (weighted_continuous width d n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (weighted_support width hwidth d n))

include hwidth in
private theorem weight_zero_left (d : ℝ) (n : ℕ) :
    weighted width d n (pulseLeft width n) = 0 := by
  have ha : pulseLeft width n - pulseScale n = -width n := by
    unfold pulseLeft
    ring
  simp [weighted, pulse, pulseTent, ha, abs_of_pos (hwidth n).1, (hwidth n).1.ne']

include hwidth in
private theorem integral_weight_abs (d : ℝ) (n : ℕ) :
    (∫ x, ‖weighted width d n x‖) ≤ 16 * |d| * pulseScale n * width n := by
  have hsupport : support (fun x => ‖weighted width d n x‖) ⊆
      Ioc (pulseLeft width n) (pulseRight width n) := by
    intro x hx
    have hmem : x ∈ support (weighted width d n) := by simpa using hx
    have hm := weighted_support width hwidth d n hmem
    refine ⟨lt_of_le_of_ne hm.1 ?_, hm.2⟩
    intro heq
    exact hmem (heq ▸ weight_zero_left width hwidth d n)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupport]
  have hlr : pulseLeft width n ≤ pulseRight width n := by
    dsimp [pulseLeft, pulseRight]
    linarith [(hwidth n).1]
  calc
    ∫ x in pulseLeft width n..pulseRight width n, ‖weighted width d n x‖ =
        ‖∫ x in pulseLeft width n..pulseRight width n, ‖weighted width d n x‖‖ := by
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hlr (fun _ _ => norm_nonneg _))]
    _ ≤ _ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x => ‖weighted width d n x‖) (a := pulseLeft width n)
        (b := pulseRight width n) (fun x _ => by simpa using weighted_norm width hwidth d n x)
      rw [abs_of_nonneg (sub_nonneg.mpr hlr)] at h
      convert h using 1
      unfold pulseLeft pulseRight
      ring

include hwidth in
private theorem density_primitive_bound {l u γ : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4)
    (hu : 1 / 4 ≤ u) (hγ : 0 ≤ γ)
    (hdecay : ∀ n, width n ≤ pulseScale n * pulseScale n ^ γ / 8)
    {t : ℝ} (ht : 0 < t) :
    |(∫ x in 0..t, density width l u x) - t ^ 2 / 2| ≤
      (2 * u) * (4 / 3) * ((8 / 7) * t) ^ 2 * ((8 / 7) * t) ^ γ := by
  let d := amplitude l u
  let μ := volume.restrict (Ioc 0 t)
  let F := fun n : ℕ => ∫ x, ‖weighted width (d n) n x‖ ∂μ
  have hu0 : 0 ≤ u := by linarith
  have hInt (n : ℕ) : Integrable (weighted width (d n) n) μ :=
    (weighted_integrable width hwidth _ _).integrableOn
  have hF (n : ℕ) : 0 ≤ F n := integral_nonneg fun _ => norm_nonneg _
  have hBound (n : ℕ) : F n ≤ (2 * u) * pulseScale n ^ 2 * pulseScale n ^ γ := by
    have hn0 := pulseScale_pos n
    have hAbs : |d n| ≤ u := amplitude_bound hl0 hl hu n
    calc
      F n ≤ ∫ x, ‖weighted width (d n) n x‖ :=
        setIntegral_le_integral (weighted_integrable width hwidth _ _).norm
          (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ 16 * |d n| * pulseScale n * width n :=
        integral_weight_abs width hwidth _ n
      _ ≤ 16 * u * pulseScale n * (pulseScale n * pulseScale n ^ γ / 8) := by
        gcongr
        · exact (hwidth n).1.le
        · exact hdecay n
      _ = _ := by ring
  have hTailZero (n : ℕ) (hn : (8 / 7) * t < pulseScale n) : F n = 0 := by
    have hLt : t < pulseLeft width n := by linarith [left_lower width hwidth n]
    change (∫ x in Ioc 0 t, ‖weighted width (d n) n x‖) = 0
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))
      (fun x hx => by
        have h0 : weighted width (d n) n x = 0 := by
          by_contra h
          exact (hLt.not_ge ((weighted_support width hwidth _ _ h).1.trans hx.2))
        rw [h0, norm_zero])]
    simp
  have hsumNorm : Summable F := by
    refine (summable_pulseScale_square.mul_left (2 * u)).of_norm_bounded fun n => ?_
    rw [Real.norm_of_nonneg (hF n)]
    exact (hBound n).trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (pulseScale_pos n).le (pulseScale_le_one n) hγ))
  have hsum : Summable (fun n => ∫ x, weighted width (d n) n x ∂μ) :=
    hsumNorm.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  have hCont : Continuous (fun x => ∑' n : ℕ, weighted width (d n) n x) := by
    have hc := (density_continuous width hwidth hl0 hl hu).sub continuous_id
    convert hc using 1
    funext x
    dsimp [density, d]
    ring
  have hE : (∫ x in 0..t, density width l u x) - t ^ 2 / 2 =
      ∫ x in 0..t, ∑' n : ℕ, weighted width (d n) n x := by
    change (∫ x in 0..t, id x + ∑' n : ℕ, weighted width (d n) n x) - t ^ 2 / 2 = _
    rw [intervalIntegral.integral_add (continuous_id.intervalIntegrable 0 t) (hCont.intervalIntegrable 0 t)]
    have hb : (∫ x in 0..t, id x) = (t ^ 2 - (0 : ℝ) ^ 2) / 2 := integral_id
    rw [hb]
    ring
  rw [hE, intervalIntegral.integral_of_le ht.le]
  change |∫ x, ∑' n : ℕ, weighted width (d n) n x ∂μ| ≤ _
  rw [← integral_tsum_of_summable_integral_norm hInt hsumNorm, ← Real.norm_eq_abs]
  calc
    ‖∑' n : ℕ, ∫ x, weighted width (d n) n x ∂μ‖ ≤
        ∑' n : ℕ, ‖∫ x, weighted width (d n) n x ∂μ‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n, F n := hsum.norm.tsum_le_tsum (fun n => norm_integral_le_integral_norm _) hsumNorm
    _ ≤ _ := pulse_geometric_tail ht hγ (by positivity) hF hBound hTailZero

end DyadicHolderPulse

namespace DyadicHolderPulse

variable (width : ℕ → ℝ)
variable (hwidth : ∀ n, 0 < width n ∧ width n ≤ pulseScale n / 8)

include hwidth in
private theorem density_holder {l u α : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u)
    (hα : 0 < α) (hα1 : α ≤ 1) (hsc : ∀ n, pulseScale n = (8 : ℝ) ^ α * width n ^ α) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |density width l u x - density width l u y| ≤
        (1 + 32 * u * (8 : ℝ) ^ α) * |x - y| ^ α := by
  let M := 16 * u * (8 : ℝ) ^ α
  have hu0 : 0 ≤ u := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have ho : ∀ n x, x ∈ Icc (0 : ℝ) 1 → ∀ y, y ∈ Icc (0 : ℝ) 1 →
      |weighted width (amplitude l u n) n x - weighted width (amplitude l u n) n y| ≤
        M * |x - y| ^ α := by
    intro n x _ y _
    have h := pulse_weighted_holder (pulseScale_pos n) (hwidth n).1 (hwidth n).2 hα hα1
      (hsc n) (amplitude l u n) x y
    refine h.trans ?_
    dsimp [M]
    gcongr
    exact amplitude_bound hl0 hl hu n
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ j k : ℕ,
      weighted width (amplitude l u j) j x ≠ 0 →
      weighted width (amplitude l u k) k x ≠ 0 → j = k := by
    intro x _ j k hj hk
    by_contra hn
    exact disjoint_left.mp (disjoint_intervals width hwidth hn)
      (weighted_support width hwidth _ _ hj) (weighted_support width hwidth _ _ hk)
  have hp := holder_disjoint_tsum hM ho hd
  intro x hx y hy
  have hdiff : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hid : |x - y| ≤ |x - y| ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hdiff hα.le hα1
  unfold density
  rw [show x + (∑' n, weighted width (amplitude l u n) n x) -
      (y + ∑' n, weighted width (amplitude l u n) n y) =
      (x - y) + ((∑' n, weighted width (amplitude l u n) n x) -
        (∑' n, weighted width (amplitude l u n) n y)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hid (hp x hx y hy)).trans ?_)
  dsimp [M]
  ring_nf
  exact le_rfl

/-- Dyadic pulses of width proportional to the inverse-exponent power of their centers
realize any admitted curvature interval while preserving a uniform Hölder modulus. -/
theorem dyadic_holder_curvature_pulse_profile {l u α : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4)
    (hu : 1 / 4 ≤ u) (hα : 0 < α) (hα1 : α < 1) :
    ∃ g k : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ (∀ t > 0, 0 < g t) ∧
      (∀ t, g t = 4 * t * k t) ∧ (∀ t, k t ∈ Icc l u) ∧
      (∀ t > 0, |(∫ x in 0..t, g x) - t ^ 2 / 2| ≤ ((2 * u) * (4 / 3) * (8 / 7 : ℝ) ^ 2 * (8 / 7 : ℝ) ^ (α⁻¹ - 1)) * t ^ (1 + α⁻¹)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |g x - g y| ≤ (1 + 32 * u * (8 : ℝ) ^ α) * |x - y| ^ α) ∧
      {z | MapClusterPt z (𝓝[>] (0 : ℝ)) k} = Icc l u := by
  let w := fun n => pulseScale n ^ α⁻¹ / 8
  let γ := α⁻¹ - 1
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    rw [sub_nonneg, ← one_div, le_div_iff₀ hα, one_mul]
    exact hα1.le
  have hw (n : ℕ) := pulse_width_parameters (pulseScale_pos n) (pulseScale_le_one n) hα hα1
  have hwpos (n : ℕ) : 0 < w n ∧ w n ≤ pulseScale n / 8 := ⟨(hw n).1, (hw n).2.1⟩
  have hsc (n : ℕ) : pulseScale n = (8 : ℝ) ^ α * w n ^ α := (hw n).2.2
  have hdecay (n : ℕ) : w n ≤ pulseScale n * pulseScale n ^ γ / 8 := by
    dsimp [w, γ]
    have he : pulseScale n * pulseScale n ^ (α⁻¹ - 1) = pulseScale n ^ α⁻¹ := by
      calc
        pulseScale n * pulseScale n ^ (α⁻¹ - 1) =
            pulseScale n ^ (1 : ℝ) * pulseScale n ^ (α⁻¹ - 1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (pulseScale_pos n)]; ring_nf
    rw [he]
  let A := (2 * u) * (4 / 3) * (8 / 7 : ℝ) ^ 2 * (8 / 7 : ℝ) ^ γ
  refine ⟨density w l u, kappa w l u, density_continuous w hwpos hl0 hl hu, ?_,
    ?_, density_eq w l u, kappa_mem w hwpos hl hu, ?_,
    density_holder w hwpos hl0 hl hu hα hα1.le hsc, kappa_cluster w hwpos hl0 hl hu⟩
  · rw [density_eq]
    ring
  · intro t ht
    rw [density_eq]
    exact mul_pos (by positivity) (kappa_pos w hwpos hl0 hl hu t)
  · intro t ht
    refine (density_primitive_bound w hwpos hl0 hl hu hγ hdecay ht).trans_eq ?_
    have hexp : (1 + α⁻¹ : ℝ) = 2 + γ := by dsimp [γ]; ring
    rw [hexp, Real.rpow_add ht, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.mul_rpow (by norm_num : 0 ≤ (8 / 7 : ℝ)) ht.le, mul_pow]
    dsimp [A]
    ring

end DyadicHolderPulse

end
end CostTransport.CutoffEnvelope
