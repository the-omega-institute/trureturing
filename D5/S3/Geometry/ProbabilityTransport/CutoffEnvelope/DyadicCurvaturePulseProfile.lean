/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/DyadicCurvaturePulseProfile
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/DyadicCurvaturePulseProfile
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Construct positive dyadic pulse profiles with prescribed normalized cluster intervals. -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Function MeasureTheory Set
open scoped Topology

namespace DyadicPulse

set_option maxHeartbeats 1600000

noncomputable section

-- The pulse index starts at zero.
private def center (k : ℕ) : ℝ := (1 / 8) * (1 / 2) ^ k
private def width (k : ℕ) : ℝ := center k ^ 2
private def left (k : ℕ) : ℝ := center k - width k
private def right (k : ℕ) : ℝ := center k + width k

private theorem center_pos (k : ℕ) : 0 < center k := by
  unfold center
  positivity

private theorem center_le (k : ℕ) : center k ≤ 1 / 8 := by
  unfold center
  calc
    _ ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = _ := mul_one _

private theorem center_succ (k : ℕ) : center (k + 1) = center k / 2 := by
  simp only [center, pow_succ]
  ring

private theorem center_antitone : Antitone center := by
  apply antitone_nat_of_succ_le
  intro k
  rw [center_succ]
  linarith [center_pos k]

private theorem width_pos (k : ℕ) : 0 < width k := by
  exact pow_pos (center_pos k) _

private theorem left_lower (k : ℕ) : 7 / 8 * center k ≤ left k := by
  unfold left width
  nlinarith [mul_nonneg (center_pos k).le (sub_nonneg.mpr (center_le k))]

private theorem right_upper (k : ℕ) : right k ≤ 9 / 8 * center k := by
  unfold right width
  nlinarith [mul_nonneg (center_pos k).le (sub_nonneg.mpr (center_le k))]

private theorem left_pos (k : ℕ) : 0 < left k :=
  lt_of_lt_of_le (mul_pos (by norm_num) (center_pos k)) (left_lower k)

private theorem separated {j k : ℕ} (h : j < k) : right k < left j := by
  have hck := center_antitone h
  rw [center_succ] at hck
  linarith [right_upper k, left_lower j, center_pos j]

private theorem pairwise_disjoint_intervals :
    Pairwise (Disjoint on fun k : ℕ => Icc (left k) (right k)) := by
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact disjoint_left.2 fun _ hj hk => (separated h).not_ge (hj.1.trans hk.2)
  · exact disjoint_left.2 fun _ hj hk => (separated h).not_ge (hk.1.trans hj.2)

private def tent (k : ℕ) (x : ℝ) : ℝ := max 0 (1 - |x - center k| / width k)

private theorem continuous_tent (k : ℕ) : Continuous (tent k) := by
  unfold tent
  fun_prop

private theorem tent_nonneg (k : ℕ) (x : ℝ) : 0 ≤ tent k x := le_max_left _ _

private theorem tent_le_one (k : ℕ) (x : ℝ) : tent k x ≤ 1 := by
  unfold tent
  exact max_le (by norm_num)
    (sub_le_self _ (div_nonneg (abs_nonneg _) (width_pos k).le))

private theorem tent_center (k : ℕ) : tent k (center k) = 1 := by
  simp [tent]

private theorem support_tent (k : ℕ) : support (tent k) = Ioo (left k) (right k) := by
  ext x
  rw [mem_support, ← (tent_nonneg k x).lt_iff_ne', tent, lt_max_iff]
  simp only [lt_self_iff_false, false_or, sub_pos, mem_Ioo, left, right]
  rw [div_lt_iff₀ (width_pos k), one_mul, abs_lt]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem tent_zero_of_not_mem {k : ℕ} {x : ℝ} (hx : x ∉ Ioo (left k) (right k)) :
    tent k x = 0 := by
  rwa [← notMem_support, support_tent]

private def weighted (d : ℝ) (k : ℕ) (x : ℝ) : ℝ := 4 * x * d * tent k x

private theorem continuous_weighted (d : ℝ) (k : ℕ) : Continuous (weighted d k) := by
  unfold weighted
  exact ((continuous_const.mul continuous_id).mul continuous_const).mul (continuous_tent k)

private theorem support_weighted_subset (d : ℝ) (k : ℕ) :
    support (weighted d k) ⊆ Ioo (left k) (right k) := by
  intro x hx
  by_contra hn
  exact hx (by simp [weighted, tent_zero_of_not_mem hn])

private theorem integrable_weighted (d : ℝ) (k : ℕ) : Integrable (weighted d k) := by
  apply (continuous_weighted d k).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  exact (support_weighted_subset d k).trans Ioo_subset_Icc_self

private theorem norm_weighted_le (d : ℝ) (k : ℕ) (x : ℝ) :
    ‖weighted d k x‖ ≤ 8 * |d| * center k := by
  by_cases hx : x ∈ Ioo (left k) (right k)
  · have hxpos := (left_pos k).trans hx.1
    have hxle : x ≤ 2 * center k := by
      linarith [hx.2, right_upper k, center_pos k]
    simp only [weighted, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)),
      abs_of_pos hxpos, abs_of_nonneg (tent_nonneg k x)]
    calc
      _ ≤ (4 * x * |d|) * 1 :=
        mul_le_mul_of_nonneg_left (tent_le_one k x) (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        calc
          4 * x * |d| ≤ 4 * (2 * center k) * |d| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxle (by norm_num)) (abs_nonneg _)
          _ = _ := by ring
  · simp only [weighted, tent_zero_of_not_mem hx, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (center_pos k).le

private theorem integral_norm_weighted_le (d : ℝ) (k : ℕ) :
    (∫ x, ‖weighted d k x‖) ≤ 16 * |d| * center k ^ 3 := by
  have hs : support (fun x => ‖weighted d k x‖) ⊆ Ioc (left k) (right k) := by
    intro x hx
    exact Ioo_subset_Ioc_self (support_weighted_subset d k (by simpa using hx))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  have hlr : left k ≤ right k := by
    unfold left right
    linarith [width_pos k]
  calc
    (∫ x in left k..right k, ‖weighted d k x‖) =
        ‖∫ x in left k..right k, ‖weighted d k x‖‖ := by
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hlr (fun _ _ => norm_nonneg _))]
    _ ≤ _ := by
      have h' := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x => ‖weighted d k x‖) (a := left k) (b := right k)
        (fun x _ => by simpa using norm_weighted_le d k x)
      rw [abs_of_nonneg (sub_nonneg.mpr hlr)] at h'
      convert h' using 1
      unfold left right width
      ring

private theorem integral_norm_weighted_restrict_le (d : ℝ) (k : ℕ) (t : ℝ) :
    (∫ x in Ioc 0 t, ‖weighted d k x‖) ≤ 16 * |d| * center k ^ 3 :=
  (setIntegral_le_integral (integrable_weighted d k).norm
    (Eventually.of_forall fun _ => norm_nonneg _)).trans (integral_norm_weighted_le d k)

private theorem weighted_zero_on_prefix {d t : ℝ} {k : ℕ} (h : t ≤ left k) :
    ∀ x ∈ Ioc 0 t, weighted d k x = 0 := by
  intro x hx
  have hn : x ∉ Ioo (left k) (right k) := fun hi => hi.1.not_ge (hx.2.trans h)
  simp [weighted, tent_zero_of_not_mem hn]

private theorem center_add (j k : ℕ) : center (j + k) = center k * (1 / 2) ^ j := by
  simp only [center, pow_add]
  ring

private theorem tendsto_center : Tendsto center atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  change Tendsto (fun k : ℕ => (1 / 8 : ℝ) * (1 / 2) ^ k) atTop (𝓝 0)
  simpa only [mul_zero] using h.const_mul (1 / 8 : ℝ)

private theorem summable_center : Summable center :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _

private theorem center_cube_add (j k : ℕ) :
    center (j + k) ^ 3 = center k ^ 3 * (1 / 8 : ℝ) ^ j := by
  rw [center_add, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem summable_center_cube : Summable fun k => center k ^ 3 := by
  have h := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left
    (center 0 ^ 3)
  simpa only [← center_cube_add, add_zero] using h

private theorem sum_center_cube_tail (k : ℕ) :
    (∑' j : ℕ, center (j + k) ^ 3) = (8 / 7) * center k ^ 3 := by
  simp_rw [center_cube_add, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)]
  ring

-- The uniform estimate also applies when [0,t] cuts through one of the pulses.
private theorem pulse_tail_bound (d : ℕ → ℝ) (M t : ℝ) (hM : ∀ k, |d k| ≤ M) (ht : 0 < t) :
    (∑' k : ℕ, ∫ x in Ioc 0 t, ‖weighted (d k) k x‖) ≤
      16 * M * (8 / 7) * ((8 / 7) * t) ^ 3 := by
  classical
  let F := fun k : ℕ => ∫ x in Ioc 0 t, ‖weighted (d k) k x‖
  have hMn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hFn (k : ℕ) : 0 ≤ F k := integral_nonneg fun _ => norm_nonneg _
  have hFle (k : ℕ) : F k ≤ 16 * M * center k ^ 3 := by
    refine (integral_norm_weighted_restrict_le (d k) k t).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM k) (by norm_num))
      (pow_nonneg (center_pos k).le _)
  have hFs : Summable F :=
    (summable_center_cube.mul_left (16 * M)).of_norm_bounded fun k => by
      simpa [Real.norm_of_nonneg (hFn k)] using hFle k
  have hex : ∃ k, center k ≤ (8 / 7) * t := by
    have he := tendsto_center.eventually (eventually_lt_nhds (by positivity : 0 < (8 / 7) * t))
    obtain ⟨k, hk⟩ := he.exists
    exact ⟨k, hk.le⟩
  let N := Nat.find hex
  have hN : center N ≤ (8 / 7) * t := Nat.find_spec hex
  have hzero (k : ℕ) (hk : k < N) : F k = 0 := by
    have hlt : (8 / 7) * t < center k := lt_of_not_ge (Nat.find_min hex hk)
    have htleft : t ≤ left k := by linarith [left_lower k]
    change (∫ x in Ioc 0 t, ‖weighted (d k) k x‖) = 0
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))
      (fun x hx => by rw [weighted_zero_on_prefix htleft x hx, norm_zero])]
    simp
  change (∑' k, F k) ≤ _
  rw [← hFs.sum_add_tsum_nat_add N, Finset.sum_eq_zero (fun k hk => hzero k (Finset.mem_range.mp hk)), zero_add]
  have htail : Summable (fun k : ℕ => 16 * M * center (k + N) ^ 3) :=
    (summable_nat_add_iff N).2 (summable_center_cube.mul_left (16 * M))
  calc
    (∑' j, F (j + N)) ≤ ∑' j : ℕ, 16 * M * center (j + N) ^ 3 :=
      ((summable_nat_add_iff N).2 hFs).tsum_le_tsum (fun j => hFle (j + N)) htail
    _ = 16 * M * (8 / 7) * center N ^ 3 := by
      rw [tsum_mul_left, sum_center_cube_tail]
      ring
    _ ≤ _ := by
      gcongr
      exact (center_pos N).le

private def target (l u : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then u else l + (1 / 4 - l) / ((k : ℝ) + 2)

private def amplitude (l u : ℝ) (k : ℕ) : ℝ := target l u k - 1 / 4

private def kappa (l u x : ℝ) : ℝ := 1 / 4 + ∑' k : ℕ, amplitude l u k * tent k x

private def g (l u x : ℝ) : ℝ := x + ∑' k : ℕ, weighted (amplitude l u k) k x

private theorem target_mem {l u : ℝ} (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) (k : ℕ) :
    target l u k ∈ Icc l u := by
  unfold target
  split
  · exact ⟨hl.trans hu, le_rfl⟩
  · have hd : 0 ≤ ((k : ℝ) + 2) := by positivity
    have hp : 0 ≤ (1 / 4 - l) / ((k : ℝ) + 2) := div_nonneg (sub_nonneg.mpr hl) hd
    have hh : (1 / 4 - l) / ((k : ℝ) + 2) ≤ 1 / 4 - l :=
      div_le_self (sub_nonneg.mpr hl) (by exact_mod_cast (show 1 ≤ k + 2 by omega))
    exact ⟨by linarith, by linarith⟩

private theorem target_pos {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) (k : ℕ) :
    0 < target l u k := by
  unfold target
  split
  · linarith
  · by_cases hp : 0 < l
    · exact add_pos_of_pos_of_nonneg hp (div_nonneg (sub_nonneg.mpr hl) (by positivity))
    · have he : l = 0 := le_antisymm (le_of_not_gt hp) hl0
      rw [he]
      positivity

private theorem abs_amplitude_le {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) (k : ℕ) :
    |amplitude l u k| ≤ u := by
  have hh := target_mem hl hu k
  unfold amplitude
  exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

private theorem tent_zero_other {k j : ℕ} {x : ℝ} (h : j ≠ k) (hx : x ∈ Icc (left k) (right k)) :
    tent j x = 0 := by
  apply tent_zero_of_not_mem
  intro hj
  exact (disjoint_left.mp (pairwise_disjoint_intervals h)) (Ioo_subset_Icc_self hj) hx

private theorem kappa_on {l u x : ℝ} {k : ℕ} (hx : x ∈ Icc (left k) (right k)) :
    kappa l u x = (1 - tent k x) * (1 / 4) + tent k x * target l u k := by
  unfold kappa
  rw [tsum_eq_single k]
  · unfold amplitude
    ring
  · intro j hj
    rw [tent_zero_other hj hx, mul_zero]

private theorem kappa_off {l u x : ℝ} (hx : ∀ k, x ∉ Icc (left k) (right k)) :
    kappa l u x = 1 / 4 := by
  have he : (fun k : ℕ => amplitude l u k * tent k x) = 0 := by
    funext k
    simp [tent_zero_of_not_mem (fun h => hx k (Ioo_subset_Icc_self h))]
  unfold kappa
  rw [he]
  change 1 / 4 + (∑' _ : ℕ, (0 : ℝ)) = 1 / 4
  simp

private theorem kappa_mem {l u : ℝ} (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) (x : ℝ) :
    kappa l u x ∈ Icc l u := by
  by_cases h : ∃ k, x ∈ Icc (left k) (right k)
  · obtain ⟨k, hk⟩ := h
    rw [kappa_on hk]
    have h0 := tent_nonneg k x
    have h1 := tent_le_one k x
    have hm := target_mem hl hu k
    constructor
    · have hA := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hl)
      have hB := mul_nonneg h0 (sub_nonneg.mpr hm.1)
      nlinarith only [hA, hB]
    · have hA := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hu)
      have hB := mul_nonneg h0 (sub_nonneg.mpr hm.2)
      nlinarith only [hA, hB]
  · rw [kappa_off (fun k hk => h ⟨k, hk⟩)]
    exact ⟨hl, hu⟩

private theorem kappa_pos {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) (x : ℝ) :
    0 < kappa l u x := by
  by_cases h : ∃ k, x ∈ Icc (left k) (right k)
  · obtain ⟨k, hk⟩ := h
    rw [kappa_on hk]
    have h0 := tent_nonneg k x
    have h1 := tent_le_one k x
    have hp := target_pos hl0 hl hu k
    by_cases hz : tent k x = 0
    · simp [hz]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr h1) (by norm_num)) (mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) hp)
  · rw [kappa_off (fun k hk => h ⟨k, hk⟩)]
    norm_num

private theorem kappa_center (l u : ℝ) (k : ℕ) : kappa l u (center k) = target l u k := by
  rw [kappa_on (k := k) (by
    exact ⟨by unfold left; linarith [width_pos k], by unfold right; linarith [width_pos k]⟩),
    tent_center]
  ring

private theorem g_eq (l u x : ℝ) : g l u x = 4 * x * kappa l u x := by
  unfold g kappa weighted
  simp_rw [mul_assoc (4 * x), tsum_mul_left]
  ring

private theorem continuous_g {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) :
    Continuous (g l u) := by
  apply continuous_id.add
  apply continuous_tsum (fun k => continuous_weighted _ k) (summable_center.mul_left (8 * u))
  intro k x
  refine (norm_weighted_le _ k x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_amplitude_le hl0 hl hu k) (by norm_num))
    (center_pos k).le

private theorem g_zero (l u : ℝ) : g l u 0 = 0 := by rw [g_eq]; ring

private theorem g_pos {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u)
    {x : ℝ} (hx : 0 < x) : 0 < g l u x := by
  rw [g_eq]
  exact mul_pos (by positivity) (kappa_pos hl0 hl hu x)

private theorem continuousOn_kappa {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) :
    ContinuousOn (kappa l u) (Ioi 0) := by
  apply ((continuous_g hl0 hl hu).continuousOn.div
    (show ContinuousOn (fun x : ℝ => 4 * x) (Ioi 0) by fun_prop)
    (fun x hx => by have : 0 < x := hx; positivity)).congr
  intro x hx
  change kappa l u x = g l u x / (4 * x)
  rw [g_eq]
  have hx' : 0 < x := hx
  field_simp

private theorem primitive_bound {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u)
    {t : ℝ} (ht : 0 < t) :
    |(∫ x in 0..t, g l u x) - t ^ 2 / 2| ≤
      16 * u * (8 / 7) * ((8 / 7) * t) ^ 3 := by
  let d := amplitude l u
  let μ := volume.restrict (Ioc 0 t)
  have hInt (k : ℕ) : Integrable (weighted (d k) k) μ := (integrable_weighted _ _).integrableOn
  have hnorm (k : ℕ) : (∫ x, ‖weighted (d k) k x‖ ∂μ) ≤ 16 * u * center k ^ 3 := by
    refine (integral_norm_weighted_restrict_le _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_amplitude_le hl0 hl hu k) (by norm_num))
      (pow_nonneg (center_pos k).le _)
  have hSumNorm : Summable (fun k => ∫ x, ‖weighted (d k) k x‖ ∂μ) :=
    (summable_center_cube.mul_left (16 * u)).of_norm_bounded fun k => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hnorm k
  have hSum : Summable (fun k => ∫ x, weighted (d k) k x ∂μ) :=
    hSumNorm.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  have hCont : Continuous (fun x => ∑' k : ℕ, weighted (d k) k x) :=
    continuous_tsum (fun k => continuous_weighted _ k) (summable_center.mul_left (8 * u))
      (fun k x => (norm_weighted_le _ k x).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_amplitude_le hl0 hl hu k) (by norm_num)) (center_pos k).le))
  have he : (∫ x in 0..t, g l u x) - t ^ 2 / 2 =
      ∫ x in 0..t, ∑' k : ℕ, weighted (d k) k x := by
    change (∫ x in 0..t, id x + ∑' k : ℕ, weighted (d k) k x) - t ^ 2 / 2 = _
    rw [intervalIntegral.integral_add (continuous_id.intervalIntegrable 0 t)
      (hCont.intervalIntegrable 0 t)]
    have hb : (∫ x in 0..t, id x) = (t ^ 2 - (0 : ℝ) ^ 2) / 2 := integral_id
    rw [hb]
    ring
  rw [he, intervalIntegral.integral_of_le ht.le]
  change |∫ x, ∑' k : ℕ, weighted (d k) k x ∂μ| ≤ _
  rw [← integral_tsum_of_summable_integral_norm hInt hSumNorm, ← Real.norm_eq_abs]
  calc
    ‖∑' k : ℕ, ∫ x, weighted (d k) k x ∂μ‖ ≤ ∑' k : ℕ, ‖∫ x, weighted (d k) k x ∂μ‖ :=
      norm_tsum_le_tsum_norm hSum.norm
    _ ≤ ∑' k : ℕ, ∫ x, ‖weighted (d k) k x‖ ∂μ :=
      hSum.norm.tsum_le_tsum (fun k => norm_integral_le_integral_norm _) hSumNorm
    _ ≤ _ := pulse_tail_bound d u t (abs_amplitude_le hl0 hl hu) ht

private theorem kappa_high_centers (l u : ℝ) (j : ℕ) : kappa l u (center (2 * j)) = u := by
  rw [kappa_center, target, ite_eq_left (by omega)]

private theorem kappa_low_centers (l u : ℝ) (j : ℕ) :
    kappa l u (center (2 * j + 1)) = l + (1 / 4 - l) / (((2 * j + 1 : ℕ) : ℝ) + 2) := by
  rw [kappa_center, target, ite_eq_right (by omega)]

private theorem tendsto_center_right : Tendsto center atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_center, Eventually.of_forall center_pos⟩

private theorem tendsto_even_indices : Tendsto (fun j : ℕ => 2 * j) atTop atTop :=
  tendsto_atTop_mono (fun j => by dsimp [id]; omega) tendsto_id

private theorem tendsto_odd_indices : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
  tendsto_atTop_mono (fun j => by dsimp [id]; omega) tendsto_id

private theorem tendsto_kappa_high_centers (l u : ℝ) :
    Tendsto (fun j => kappa l u (center (2 * j))) atTop (𝓝 u) := by
  simpa only [kappa_high_centers] using (tendsto_const_nhds (x := u) :
    Tendsto (fun _ : ℕ => u) atTop (𝓝 u))

private theorem tendsto_kappa_low_centers (l u : ℝ) :
    Tendsto (fun j => kappa l u (center (2 * j + 1))) atTop (𝓝 l) := by
  have hd : Tendsto (fun j : ℕ => (((2 * j + 1 : ℕ) : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop.comp tendsto_odd_indices)
  have hz := hd.const_div_atTop (1 / 4 - l)
  simpa only [kappa_low_centers, add_zero] using hz.const_add l

private theorem cluster_kappa_eq {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) :
    {z : ℝ | MapClusterPt z (𝓝[>] (0 : ℝ)) (kappa l u)} = Icc l u := by
  have hL : MapClusterPt l (𝓝[>] (0 : ℝ)) (kappa l u) :=
    MapClusterPt.of_comp (tendsto_center_right.comp tendsto_odd_indices)
      (tendsto_kappa_low_centers l u).mapClusterPt
  have hU : MapClusterPt u (𝓝[>] (0 : ℝ)) (kappa l u) :=
    MapClusterPt.of_comp (tendsto_center_right.comp tendsto_even_indices)
      (tendsto_kappa_high_centers l u).mapClusterPt
  have hb (z : ℝ) : MapClusterPt z (𝓝[>] (0 : ℝ)) (kappa l u) ↔
      ∀ b > 0, z ∈ closure (kappa l u '' Ioo 0 b) :=
    ((nhdsGT_basis (0 : ℝ)).map (kappa l u)).clusterPt_iff_forall_mem_closure
  ext z
  change MapClusterPt z (𝓝[>] (0 : ℝ)) (kappa l u) ↔ z ∈ Icc l u
  constructor
  · intro hz
    exact isClosed_Icc.mem_of_mapClusterPt hz (Eventually.of_forall (kappa_mem hl hu))
  · intro hz
    exact (hb z).mpr fun b hb0 => by
      have hpre : IsPreconnected (closure (kappa l u '' Ioo 0 b)) :=
        (isPreconnected_Ioo.image _ ((continuousOn_kappa hl0 hl hu).mono Ioo_subset_Ioi_self)).closure
      have hleft : l ∈ closure (kappa l u '' Ioo 0 b) := (hb l).mp hL b hb0
      have hright : u ∈ closure (kappa l u '' Ioo 0 b) := (hb u).mp hU b hb0
      exact hpre.ordConnected.out hleft hright hz

private theorem primitive_bound_cubic {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) :
    ∀ t > 0, |(∫ x in 0..t, g l u x) - t ^ 2 / 2| ≤ (16 * u * (8 / 7) ^ 4) * t ^ 3 := by
  intro t ht
  convert primitive_bound hl0 hl hu ht using 1
  ring

end
end DyadicPulse

namespace CostTransport.CutoffEnvelope

/-- A continuous positive incoming profile realizes the prescribed normalized cluster interval
while the primitive differs from its fixed quadratic baseline by a uniform cubic error. -/
theorem dyadic_curvature_pulse_profile {l u : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) (hu : 1 / 4 ≤ u) :
    ∃ g k : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ (∀ t > 0, 0 < g t) ∧
      (∀ t, g t = 4 * t * k t) ∧ (∀ t, k t ∈ Icc l u) ∧
      (∀ t > 0, |(∫ x in 0..t, g x) - t ^ 2 / 2| ≤ (16 * u * (8 / 7) ^ 4) * t ^ 3) ∧
      {z | MapClusterPt z (𝓝[>] (0 : ℝ)) k} = Icc l u := by
  exact ⟨DyadicPulse.g l u, DyadicPulse.kappa l u, DyadicPulse.continuous_g hl0 hl hu,
    DyadicPulse.g_zero l u, fun t ht => DyadicPulse.g_pos hl0 hl hu ht, DyadicPulse.g_eq l u,
    DyadicPulse.kappa_mem hl hu, DyadicPulse.primitive_bound_cubic hl0 hl hu,
    DyadicPulse.cluster_kappa_eq hl0 hl hu⟩

end CostTransport.CutoffEnvelope
