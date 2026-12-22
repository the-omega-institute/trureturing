/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureCluster
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureCluster
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Classify bounded ordinary-curvature cluster sets at fixed primitive and cubic rates. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffSmoothness
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter
open scoped Topology

set_option autoImplicit false

namespace WeightedCubicBound

private theorem continuousOn_Icc_of_right_continuity_and_hasDerivAt
    {F F' : ℝ → ℝ} {d b : ℝ} (hb : b < d)
    (hzero : ContinuousWithinAt F (Ici 0) 0)
    (hF : ∀ t ∈ Ioo 0 d, HasDerivAt F (F' t) t) :
    ContinuousOn F (Icc 0 b) := by
  intro t ht
  rcases ht.1.eq_or_lt with h | ht₀
  · subst t
    exact hzero.mono fun _ hx => hx.1
  · exact (hF t ⟨ht₀, ht.2.trans_lt hb⟩).continuousAt.continuousWithinAt

/-- Two Cauchy mean-value applications evaluate the normalized cubic at an interior point. -/
private theorem exists_eq_div_six_of_weighted_derivatives
    {E D K : ℝ → ℝ} {d s : ℝ}
    (hEc : ContinuousWithinAt E (Ici 0) 0)
    (hDc : ContinuousWithinAt D (Ici 0) 0)
    (hE₀ : E 0 = 0) (hD₀ : D 0 = 0)
    (hE : ∀ t ∈ Ioo 0 d, HasDerivAt E (D t) t)
    (hD : ∀ t ∈ Ioo 0 d, HasDerivAt D (t * K t) t)
    (hs : s ∈ Ioo 0 d) :
    ∃ r ∈ Ioo 0 s, E s / s ^ 3 = K r / 6 := by
  obtain ⟨t, ht, hEt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope E D hs.1
    (continuousOn_Icc_of_right_continuity_and_hasDerivAt hs.2 hEc hE)
    (fun x hx => hE x ⟨hx.1, hx.2.trans hs.2⟩)
    (fun x : ℝ => x ^ 3) (fun x => 3 * x ^ 2) (continuous_id.pow 3).continuousOn
    (fun x _ => by simpa using hasDerivAt_pow 3 x)
  have htd : t < d := ht.2.trans hs.2
  obtain ⟨r, hr, hDr⟩ := exists_ratio_hasDerivAt_eq_ratio_slope D (fun x => x * K x) ht.1
    (continuousOn_Icc_of_right_continuity_and_hasDerivAt htd hDc hD)
    (fun x hx => hD x ⟨hx.1, hx.2.trans htd⟩)
    (fun x : ℝ => x ^ 2) (fun x => 2 * x) (continuous_id.pow 2).continuousOn
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
  norm_num [hE₀] at hEt
  norm_num [hD₀] at hDr
  have hDformula : D t = t ^ 2 * K r / 2 := by
    apply mul_left_cancel₀ hr.1.ne'
    linear_combination -hDr / 2
  refine ⟨r, ⟨hr.1, hr.2.trans ht.2⟩, (div_eq_iff (pow_ne_zero 3 hs.1.ne')).2 ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 ht.1.ne')
  rw [hDformula] at hEt
  linear_combination -hEt / 3

/-- A right-hand limit of `1 / 24` places `1 / 4` between the right-hand limits inferior
and superior of the bounded coefficient. -/
private theorem liminf_le_quarter_le_limsup_of_tendsto
    {E D K : ℝ → ℝ} {d l u : ℝ} (hd : 0 < d)
    (hEc : ContinuousWithinAt E (Ici 0) 0)
    (hDc : ContinuousWithinAt D (Ici 0) 0)
    (hE₀ : E 0 = 0) (hD₀ : D 0 = 0)
    (hE : ∀ t ∈ Ioo 0 d, HasDerivAt E (D t) t)
    (hD : ∀ t ∈ Ioo 0 d, HasDerivAt D (t * K t) t)
    (hK : ∀ t ∈ Ioo 0 d, l ≤ K t ∧ K t ≤ u)
    (hlim : Tendsto (fun s => E s / s ^ 3) (𝓝[>] 0) (𝓝 (1 / 24))) :
    liminf K (𝓝[>] 0) ≤ 1 / 4 ∧ 1 / 4 ≤ limsup K (𝓝[>] 0) := by
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 d := Ioo_mem_nhdsGT hd
  have htransfer (P : ℝ → Prop) (hP : ∀ᶠ r in 𝓝[>] 0, P (K r / 6)) :
      ∀ᶠ s in 𝓝[>] 0, P (E s / s ^ 3) := by
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hP.and hnear)
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    obtain ⟨r, hr, he⟩ :=
      exists_eq_div_six_of_weighted_derivatives hEc hDc hE₀ hD₀ hE hD (hsub hs).2
    rw [he]
    exact (hsub ⟨hr.1, hr.2.trans hs.2⟩).1
  constructor
  · apply liminf_le_of_le (isBoundedUnder_of_eventually_ge (hnear.mono fun s hs => (hK s hs).1))
    intro b hb
    have hbound := htransfer (fun x => b / 6 ≤ x)
      (hb.mono fun _ h => div_le_div_of_nonneg_right h (by norm_num))
    linarith only [ge_of_tendsto hlim hbound]
  · apply le_limsup_of_le (isBoundedUnder_of_eventually_le (hnear.mono fun s hs => (hK s hs).2))
    intro b hb
    have hbound := htransfer (fun x => x ≤ b / 6)
      (hb.mono fun _ h => div_le_div_of_nonneg_right h (by norm_num))
    linarith only [le_of_tendsto hlim hbound]

end WeightedCubicBound

open Filter Function MeasureTheory Set
open scoped Topology

namespace DyadicPulse

set_option maxHeartbeats 1600000

noncomputable section

-- Index k represents the pulse with n = k + 1.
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

private theorem pairwise_disjoint_tsupport :
    Pairwise (Disjoint on fun k : ℕ => tsupport (tent k)) := by
  intro j k hjk
  have hsub (i : ℕ) : tsupport (tent i) ⊆ Icc (left i) (right i) :=
    closure_minimal (by rw [support_tent]; exact Ioo_subset_Icc_self) isClosed_Icc
  exact (pairwise_disjoint_intervals hjk).mono (hsub j) (hsub k)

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

open CostTransport.JointCappedZeroMoments Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private noncomputable def baselineBudget (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x

private noncomputable def baselineMoment (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * f x

private noncomputable def cutoffEnvelope {f : ℝ → ℝ} (hf : Continuous f) : ℝ → ℝ :=
  envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) (densityCap hf) (baselineBudget f)

private noncomputable def baselineQuadratic {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ) : ℝ :=
  cutoffEnvelope hf 1 + baselineMoment f * (b - 1) + baselineBudget f / 4 * (b ^ 2 - 1)

private noncomputable def leftPrimitive (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..(-1 + t), f x

private noncomputable def rightPrimitive (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, f x

private noncomputable def curvatureExcess {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) : ℝ :=
  (deriv (deriv (cutoffEnvelope hf)) (1 - s) - baselineBudget f / 2) / s

private theorem budget_readout {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (densityCap hf : Measure ℝ).real (Ioc 0 1) = baselineBudget f := by
  have h := (tail_readouts hf (fun x _ => hn x)
    (L := -1) (R := 0) le_rfl (by norm_num) (by norm_num)).1
  simpa [baselineBudget] using h

private theorem quadratic_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ) :
    HasDerivAt (baselineQuadratic hf) (baselineMoment f + baselineBudget f * b / 2) b := by
  have h := hasDerivAt_id b
  convert (((h.sub_const 1).const_mul (baselineMoment f)).const_add (cutoffEnvelope hf 1)).add
    (((h.pow 2).sub_const 1).const_mul (baselineBudget f / 4)) using 1
  · rfl
  · norm_num [id]
    ring

private theorem baseline_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : b ∈ Ico 1 2) :
    HasDerivAt (cutoffEnvelope hf) (baselineMoment f + baselineBudget f * b / 2) b := by
  have hclip : -b ≤ (-1 : ℝ) := by linarith [hb.1]
  have hb' : b ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hb.1], hb.2⟩
  have hm : (∫ x in (-1 : ℝ)..max (-1) (-b), f x) + (∫ x in (0 : ℝ)..1, f x)
      = baselineBudget f := by simp [max_eq_left hclip, baselineBudget]
  have h := derivativeAtClippedTails hf (fun x _ => hn x) (R := 0) (L := -b)
    (by norm_num) (by linarith [hb.1]) hb' (by ring) hm
  simpa [max_eq_left hclip, cutoffEnvelope, baselineMoment] using h

private theorem baseline_agrees {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    ∀ b ∈ Ico (1 : ℝ) 2, cutoffEnvelope hf b = baselineQuadratic hf b := by
  intro b hb
  let G := fun x => cutoffEnvelope hf x - baselineQuadratic hf x
  have hD (x : ℝ) (hx : x ∈ Icc 1 b) : HasDerivAt G 0 x := by
    have h := (baseline_hasDerivAt hf hn ⟨hx.1, hx.2.trans_lt hb.2⟩).sub (quadratic_hasDerivAt hf x)
    change HasDerivAt G _ x at h
    simpa only [sub_self] using h
  have hc : ContinuousOn G (Icc 1 b) :=
    fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hc
    (fun x hx => (hD x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) b ⟨hb.1, le_rfl⟩
  simpa [G, baselineQuadratic, sub_eq_zero] using hconst

private theorem baseline_deriv_continuousAt {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    ContinuousAt (deriv (cutoffEnvelope hf)) 1 := by
  have hstart : (∫ x in (-1 : ℝ)..max (-1) (-1), f x) + (∫ x in (0 : ℝ)..1, f x)
      = baselineBudget f := by simp [baselineBudget]
  obtain ⟨left, right, hl, hr, hcl, hcr, _, hnear⟩ :=
    pairedClippedTailsNear hf hn (L := -1) (R := 0) (c := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hstart
  let moment := fun x => x * f x
  have hm : Continuous moment := continuous_id.mul hf
  let candidate := fun b : ℝ =>
    (∫ x in (-1 : ℝ)..max (-1) (left (-b)), moment x) +
      (∫ x in right (-b)..(1 : ℝ), moment x) + baselineBudget f * b / 2
  have hmap : Tendsto (fun b : ℝ => -b) (𝓝 1) (𝓝 (-1)) := by
    simpa using (continuous_neg.continuousAt (x := (1 : ℝ))).tendsto
  have hleft : ContinuousAt (fun b : ℝ => left (-b)) 1 := hcl.comp continuous_neg.continuousAt
  have hright : ContinuousAt (fun b : ℝ => right (-b)) 1 := hcr.comp continuous_neg.continuousAt
  have hfront : Continuous (fun t : ℝ => ∫ x in (-1 : ℝ)..t, moment x) :=
    continuous_iff_continuousAt.mpr fun t => (hm.integral_hasStrictDerivAt (-1) t).hasDerivAt.continuousAt
  have hback : Continuous (fun t : ℝ => ∫ x in t..(1 : ℝ), moment x) := by
    have h : Continuous (fun t : ℝ => ∫ x in (1 : ℝ)..t, moment x) :=
      continuous_iff_continuousAt.mpr fun t => (hm.integral_hasStrictDerivAt 1 t).hasDerivAt.continuousAt
    have hneg : Continuous (fun t : ℝ => -(∫ x in (1 : ℝ)..t, moment x)) := h.neg
    convert hneg using 1
    ext t
    exact intervalIntegral.integral_symm (f := moment) 1 t
  have hcand : ContinuousAt candidate 1 :=
    ((hfront.continuousAt.comp (continuousAt_const.max hleft)).add
      (hback.continuousAt.comp hright)).add
      (((continuous_const.mul continuous_id).div_const 2).continuousAt)
  apply hcand.congr
  filter_upwards [hmap.eventually hnear] with b hb
  obtain ⟨hR, hLR, hs, hcenter, hmass⟩ := hb
  have hb' : b ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact (derivativeAtClippedTails hf (fun x _ => hn x) hR hLR hb' hcenter hmass).deriv.symm

private theorem matched_primitives {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ}
    (hs : 0 < s) (hleft : ∀ t ∈ Ioo 0 s, 0 < f (-1 + t))
    (hright : ∀ t ∈ Ioo 0 s, 0 < f t) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p + q = s ∧ leftPrimitive f p = rightPrimitive f q := by
  have hdL (t : ℝ) : HasDerivAt (leftPrimitive f) (f (-1 + t)) t := by
    have h := (hf.integral_hasStrictDerivAt (-1) (-1 + t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_add (-1))
    change HasDerivAt (leftPrimitive f) _ t at h
    simpa only [mul_one] using h
  have hdR (t : ℝ) : HasDerivAt (rightPrimitive f) (f t) t :=
    (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hcL : Continuous (leftPrimitive f) := continuous_iff_continuousAt.mpr fun t => (hdL t).continuousAt
  have hcR : Continuous (rightPrimitive f) := continuous_iff_continuousAt.mpr fun t => (hdR t).continuousAt
  have hL := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcL.continuousOn (by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hdL t).deriv]
    exact hleft t ht)
  have hR := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcR.continuousOn (by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hdR t).deriv]
    exact hright t ht)
  have hposL : 0 < leftPrimitive f s := by
    simpa [leftPrimitive] using hL (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  have hposR : 0 < rightPrimitive f s := by
    simpa [rightPrimitive] using hR (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  let F := fun p => leftPrimitive f p - rightPrimitive f (s - p)
  have hF : Continuous F := hcL.sub (hcR.comp (continuous_const.sub continuous_id))
  have hStart : F 0 < 0 := by simpa [F, leftPrimitive] using neg_neg_of_pos hposR
  have hEnd : 0 < F s := by simpa [F, rightPrimitive] using hposL
  obtain ⟨p, hp, hFp⟩ :=
    (intermediate_value_Icc hs.le hF.continuousOn) (show (0 : ℝ) ∈ Icc (F 0) (F s) from
      ⟨hStart.le, hEnd.le⟩)
  have hp' : 0 < p := lt_of_le_of_ne hp.1 fun he => hStart.ne (he ▸ hFp)
  have hps : p < s := lt_of_le_of_ne hp.2 fun he => hEnd.ne' (he ▸ hFp)
  exact ⟨p, s - p, hp', sub_pos.mpr hps, by ring, sub_eq_zero.mp hFp⟩

private theorem matched_tail_budget {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {p q : ℝ} (hp : 0 ≤ p) (horder : -1 + p ≤ q) (hq : q ≤ 1)
    (hm : leftPrimitive f p = rightPrimitive f q) :
    (densityCap hf : Measure ℝ).real (Ico (-1) (-1 + p) ∪ Ioc q 1) = baselineBudget f := by
  rw [(tail_readouts hf (fun x _ => hn x) (by linarith) horder hq).1]
  change leftPrimitive f p + _ = _
  rw [hm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 q) (hf.intervalIntegrable q 1)

private theorem curvature_local {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hsum : p + q = s)
    (horder : -1 + p < q) (hq1 : q < 1) (hpos : 0 < f q)
    (hm : leftPrimitive f p = rightPrimitive f q) :
    let b := 1 - s
    let c := (q - (-1 + p)) * f (-1 + p) * f q / (f (-1 + p) + f q)
    DifferentiableAt ℝ (cutoffEnvelope hf) b ∧
      HasDerivAt (deriv (cutoffEnvelope hf)) (baselineBudget f / 2 + c) b ∧
      ContinuousAt (curvatureExcess hf) s := by
  let b := 1 - s
  have hleft : -1 < -1 + p := by linarith
  have hc : (-1 + p) + q = -b := by dsimp [b]; linarith
  have hmass := matched_tail_budget hf hn hp.le horder.le hq1.le hm
  obtain ⟨left, right, hl, hr, hcl, hcr, hnear, hcurve⟩ :=
    interiorCurvatureNonneg hf hn hleft horder hq1 hpos hc hmass
  refine ⟨(derivativeAtTwoTails (densityCap_supp hf) hleft horder hq1 hc hmass).differentiableAt,
    hcurve, ?_⟩
  let V := fun z => (right z - left z) * f (left z) * f (right z) /
    (f (left z) + f (right z))
  have hpos' : 0 < f (right b) := hr ▸ hpos
  have hsumpos : 0 < f (left b) + f (right b) := add_pos_of_nonneg_of_pos (hn _) hpos'
  have hLf : ContinuousAt (fun z => f (left z)) b := hf.continuousAt.comp hcl
  have hRf : ContinuousAt (fun z => f (right z)) b := hf.continuousAt.comp hcr
  have hV : ContinuousAt V b := (((hcr.sub hcl).mul hLf).mul hRf).div
    (hLf.add hRf) hsumpos.ne'
  have hposnear : ∀ᶠ z in 𝓝 b, 0 < f (right z) := hRf (Ioi_mem_nhds hpos')
  have hEq : (fun z => deriv (deriv (cutoffEnvelope hf)) z - baselineBudget f / 2) =ᶠ[𝓝 b] V := by
    filter_upwards [hnear, hposnear] with z hz hposz
    obtain ⟨_, _, _, _, _, _, _, hDz⟩ :=
      interiorCurvatureNonneg hf hn hz.1 hz.2.1 hz.2.2.1 hposz hz.2.2.2.1 hz.2.2.2.2
    have hzD := hDz.deriv
    change deriv (deriv (cutoffEnvelope hf)) z = _ at hzD
    change deriv (deriv (cutoffEnvelope hf)) z - _ = _
    rw [hzD]
    exact add_sub_cancel_left _ _
  have hnum : ContinuousAt (fun z => deriv (deriv (cutoffEnvelope hf)) z - baselineBudget f / 2) b :=
    hV.congr hEq.symm
  have hshift : ContinuousAt (fun t : ℝ => 1 - t) s :=
    (continuous_const.sub continuous_id).continuousAt
  have hcomp : ContinuousAt (fun t => deriv (deriv (cutoffEnvelope hf)) (1 - t) -
      baselineBudget f / 2) s := hnum.comp (f := fun t : ℝ => 1 - t) hshift
  exact hcomp.div continuous_id.continuousAt hs.ne'

private theorem continuous_cluster_interval {K : ℝ → ℝ} {d l u : ℝ} (hd : 0 < d)
    (hc : ContinuousOn K (Ioo 0 d)) (hk : ∀ s ∈ Ioo 0 d, l ≤ K s ∧ K s ≤ u) :
    {z | MapClusterPt z (𝓝[>] (0 : ℝ)) K} =
      Icc (liminf K (𝓝[>] 0)) (limsup K (𝓝[>] 0)) := by
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 d := Ioo_mem_nhdsGT hd
  have hbL : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) K :=
    isBoundedUnder_of_eventually_ge (hnear.mono fun s hs => (hk s hs).1)
  have hbU : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) K :=
    isBoundedUnder_of_eventually_le (hnear.mono fun s hs => (hk s hs).2)
  have hL : MapClusterPt (liminf K (𝓝[>] 0)) (𝓝[>] 0) K :=
    MapClusterPt.liminf hbU.isCobounded_ge hbL
  have hU : MapClusterPt (limsup K (𝓝[>] 0)) (𝓝[>] 0) K :=
    MapClusterPt.limsup hbL.isCobounded_le hbU
  have hclosure (z : ℝ) : MapClusterPt z (𝓝[>] (0 : ℝ)) K ↔
      ∀ b > 0, z ∈ closure (K '' Ioo 0 b) :=
    ((nhdsGT_basis (0 : ℝ)).map K).clusterPt_iff_forall_mem_closure
  ext z
  change MapClusterPt z (𝓝[>] (0 : ℝ)) K ↔ z ∈ Icc _ _
  refine ⟨fun hz => ⟨hz.liminf_le hbL, hz.le_limsup hbU⟩, fun hz => (hclosure z).mpr ?_⟩
  intro b hb
  let a := min b d
  have ha : 0 < a := lt_min hb hd
  have haD : Ioo 0 a ⊆ Ioo 0 d := Ioo_subset_Ioo_right (min_le_right b d)
  have haB : Ioo 0 a ⊆ Ioo 0 b := Ioo_subset_Ioo_right (min_le_left b d)
  have hconn : IsPreconnected (closure (K '' Ioo 0 a)) :=
    (isPreconnected_Ioo.image _ (hc.mono haD)).closure
  apply closure_mono (image_mono haB)
  exact hconn.ordConnected.out ((hclosure _).mp hL a ha) ((hclosure _).mp hU a ha) hz

private theorem necessary_curvature_interval {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ t ∈ Ioo 0 δ, 0 < f (-1 + t) ∧ 0 < f t)
    (hcubic : Tendsto (fun s => (cutoffEnvelope hf (1 - s) - baselineQuadratic hf (1 - s)) / s ^ 3)
      (𝓝[>] 0) (𝓝 (1 / 24)))
    (hbdd : ∃ l u : ℝ, ∀ᶠ s in 𝓝[>] 0, l ≤ curvatureExcess hf s ∧ curvatureExcess hf s ≤ u) :
    ∃ l u : ℝ, 0 ≤ l ∧ l ≤ 1 / 4 ∧ 1 / 4 ≤ u ∧
      {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (curvatureExcess hf)} = Icc l u := by
  obtain ⟨l, u, hb⟩ := hbdd
  obtain ⟨ε, hε, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  let d := min (min ε δ) (1 / 2)
  have hd : 0 < d := lt_min (lt_min hε hδ) (by norm_num)
  have hdε : d ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hdδ : d ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hdHalf : d ≤ 1 / 2 := min_le_right _ _
  let K := curvatureExcess hf
  let E := fun s : ℝ => cutoffEnvelope hf (1 - s) - baselineQuadratic hf (1 - s)
  let D := fun s : ℝ => baselineMoment f + baselineBudget f * (1 - s) / 2 -
    deriv (cutoffEnvelope hf) (1 - s)
  have hlocal (s : ℝ) (hs : s ∈ Ioo 0 d) :
      DifferentiableAt ℝ (cutoffEnvelope hf) (1 - s) ∧
      DifferentiableAt ℝ (deriv (cutoffEnvelope hf)) (1 - s) ∧
      ContinuousAt K s ∧ 0 ≤ K s := by
    have hp' (t : ℝ) (ht : t ∈ Ioo 0 s) := hpos t ⟨ht.1, (ht.2.trans hs.2).trans_le hdδ⟩
    obtain ⟨p, q, hp, hq, hsum, hmass⟩ :=
      matched_primitives hf hs.1 (fun t ht => (hp' t ht).1) (fun t ht => (hp' t ht).2)
    have hsh : s < 1 / 2 := hs.2.trans_le hdHalf
    have hord : -1 + p < q := by linarith
    have hq1 : q < 1 := by linarith
    have hqpos := (hp' q ⟨hq, by linarith⟩).2
    obtain ⟨hfirst, hsecond, hcont⟩ :=
      curvature_local hf hn hs.1 hp hsum hord hq1 hqpos hmass
    refine ⟨hfirst, hsecond.differentiableAt, hcont, ?_⟩
    dsimp [K, curvatureExcess]
    rw [hsecond.deriv, add_sub_cancel_left]
    exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hord.le) (hn _))
      (hn _)) (add_nonneg (hn _) (hn _))) hs.1.le
  have hanchor := baseline_hasDerivAt hf hn (b := 1) (by norm_num)
  have hlin (s : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
    (hasDerivAt_id s).const_sub 1
  have hEc : ContinuousWithinAt E (Ici 0) 0 := by
    have ha : HasDerivAt (cutoffEnvelope hf) (baselineMoment f + baselineBudget f * 1 / 2) ((fun t : ℝ => 1 - t) 0) := by
      simpa only [sub_zero] using hanchor
    have hq : HasDerivAt (baselineQuadratic hf) (baselineMoment f + baselineBudget f * 1 / 2) ((fun t : ℝ => 1 - t) 0) := by
      simpa only [sub_zero] using quadratic_hasDerivAt hf 1
    have he := (ha.comp 0 (hlin 0)).sub (hq.comp 0 (hlin 0))
    exact he.continuousAt.continuousWithinAt
  have hDc : ContinuousWithinAt D (Ici 0) 0 := by
    have hcH : ContinuousAt (deriv (cutoffEnvelope hf)) ((fun t : ℝ => 1 - t) 0) := by
      simpa only [sub_zero] using baseline_deriv_continuousAt hf hn
    have hdH : ContinuousAt (fun t => deriv (cutoffEnvelope hf) (1 - t)) 0 :=
      hcH.comp (f := fun t : ℝ => 1 - t) (hlin 0).continuousAt
    have hc : Continuous (fun s : ℝ => baselineMoment f + baselineBudget f * (1 - s) / 2) := by
      fun_prop
    exact (hc.continuousAt.sub hdH).continuousWithinAt
  have hE₀ : E 0 = 0 := by simp [E, baselineQuadratic]
  have hD₀ : D 0 = 0 := by simp [D, hanchor.deriv]
  have hE (s : ℝ) (hs : s ∈ Ioo 0 d) : HasDerivAt E (D s) s := by
    have h := (((hlocal s hs).1.hasDerivAt).comp s (hlin s)).sub
      ((quadratic_hasDerivAt hf (1 - s)).comp s (hlin s))
    change HasDerivAt E _ s at h
    convert h using 1
    dsimp [D]
    ring
  have hD (s : ℝ) (hs : s ∈ Ioo 0 d) : HasDerivAt D (s * K s) s := by
    have hQ := (((hlin s).const_mul (baselineBudget f)).div_const 2).const_add (baselineMoment f)
    have h := hQ.sub (((hlocal s hs).2.1.hasDerivAt).comp s (hlin s))
    change HasDerivAt D _ s at h
    convert h using 1
    dsimp [K, curvatureExcess]
    field_simp [hs.1.ne']
    ring
  have hk (s : ℝ) (hs : s ∈ Ioo 0 d) : l ≤ K s ∧ K s ≤ u :=
    hbound ⟨hs.1, hs.2.trans_le hdε⟩
  have hInterval := continuous_cluster_interval hd (fun s hs => (hlocal s hs).2.2.1.continuousWithinAt) hk
  obtain ⟨hl, hu⟩ :=
    WeightedCubicBound.liminf_le_quarter_le_limsup_of_tendsto hd hEc hDc hE₀ hD₀ hE hD hk hcubic
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 d := Ioo_mem_nhdsGT hd
  have hnK : ∀ᶠ s in 𝓝[>] 0, 0 ≤ K s :=
    hnear.mono fun s hs => (hlocal s hs).2.2.2
  have hNonneg := le_liminf_of_le
    (isBoundedUnder_of_eventually_le (hnear.mono fun s hs => (hk s hs).2)).isCobounded_ge hnK
  exact ⟨_, _, hNonneg, hl, hu, hInterval⟩

private noncomputable def symmetricDensity (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (min |x + 1| |x|)

private theorem symmetric_at_right (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    symmetricDensity g t = g t := by
  rw [symmetricDensity, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ t + 1),
    min_eq_right (by linarith)]

private theorem symmetric_at_left (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (1 / 2)) :
    symmetricDensity g (-1 + t) = g t := by
  unfold symmetricDensity
  rw [show -1 + t + 1 = t by ring, abs_of_nonneg ht.1, abs_of_nonpos (by linarith [ht.2]),
    min_eq_left (by linarith [ht.2])]

private theorem symmetric_primitives (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (1 / 2)) :
    leftPrimitive (symmetricDensity g) t = rightPrimitive g t ∧
      rightPrimitive (symmetricDensity g) t = rightPrimitive g t := by
  have hshift (x : ℝ) (hx : x ∈ uIcc 0 t) :
      symmetricDensity g (x + (-1)) = g x := by
    rw [uIcc_of_le ht.1] at hx
    rw [show x + (-1) = -1 + x by ring]
    exact symmetric_at_left g ⟨hx.1, hx.2.trans ht.2⟩
  constructor
  · unfold leftPrimitive rightPrimitive
    have hchange := intervalIntegral.integral_comp_add_right
      (f := symmetricDensity g) (a := 0) (b := t) (-1)
    rw [← show (∫ x in (0 : ℝ)..t, symmetricDensity g (x + (-1))) =
      (∫ x in (-1 : ℝ)..(-1 + t), symmetricDensity g x) by
        simpa only [zero_add, add_comm t] using hchange]
    exact intervalIntegral.integral_congr hshift
  · exact intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le ht.1] at hx
      exact symmetric_at_right g hx.1

private theorem symmetric_moment_difference {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ}
    (ht : t ∈ Icc 0 (1 / 2)) :
    (∫ x in (0 : ℝ)..t, x * symmetricDensity g x) -
      (∫ x in (-1 : ℝ)..(-1 + t), x * symmetricDensity g x) = rightPrimitive g t := by
  have hL : (∫ x in (-1 : ℝ)..(-1 + t), x * symmetricDensity g x) =
      ∫ x in (0 : ℝ)..t, (x + (-1)) * g x := by
    have hchange := intervalIntegral.integral_comp_add_right
      (f := fun x => x * symmetricDensity g x) (a := 0) (b := t) (-1)
    rw [← show (∫ x in (0 : ℝ)..t, (x + (-1)) * symmetricDensity g (x + (-1))) =
      (∫ x in (-1 : ℝ)..(-1 + t), x * symmetricDensity g x) by
        simpa only [zero_add, add_comm t] using hchange]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    have h := symmetric_at_left g ⟨hx.1, hx.2.trans ht.2⟩
    change (x + (-1)) * symmetricDensity g (x + (-1)) = (x + (-1)) * g x
    rw [add_comm x (-1), h]
  have hR : (∫ x in (0 : ℝ)..t, x * symmetricDensity g x) = ∫ x in (0 : ℝ)..t, x * g x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    change x * symmetricDensity g x = x * g x
    rw [symmetric_at_right g hx.1]
  rw [hL, hR]
  change _ - _ = ∫ x in (0 : ℝ)..t, g x
  have hc₁ : Continuous (fun x => x * g x) := continuous_id.mul hg
  have hc₂ : Continuous (fun x => (x + (-1)) * g x) := (continuous_id.add continuous_const).mul hg
  rw [← intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 t) (hc₂.intervalIntegrable 0 t)]
  congr 1
  funext x
  ring

private theorem primitive_rate_of_cubic_error {g : ℝ → ℝ} {c : ℝ}
    (herr : ∀ t > 0, |rightPrimitive g t - t ^ 2 / 2| ≤ c * t ^ 3) :
    Tendsto (fun t => rightPrimitive g t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (g := fun t => c * t) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
    have ht2 : 0 < t ^ 2 := pow_pos htpos _
    rw [Real.dist_eq, show rightPrimitive g t / t ^ 2 - 1 / 2 =
      (rightPrimitive g t - t ^ 2 / 2) / t ^ 2 by field_simp [htpos.ne'], abs_div,
      abs_of_pos ht2]
    exact (div_le_iff₀ ht2).2 (by simpa only [mul_assoc, pow_succ' t 2] using herr t htpos)
  · simpa using ht.const_mul c


private theorem map_half_nhdsGT : map (fun t : ℝ => t / 2) (𝓝[>] 0) = 𝓝[>] 0 := by
  let h : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (1 / 2) (by norm_num)
  have hsurj : Function.Surjective (fun t : ℝ => (1 / 2) * t) := h.surjective
  have hc := comap_mulLeft_nhdsGT_zero (x := (1 / 2 : ℝ)) (by norm_num)
  have hm := congrArg (map fun t : ℝ => (1 / 2) * t) hc
  rw [map_comap_of_surjective hsurj] at hm
  simpa only [div_eq_mul_inv, one_mul, mul_comm (a := (2 : ℝ)⁻¹)] using hm.symm

private theorem symmetric_cubic_rate {g : ℝ → ℝ} (hg : Continuous g)
    {f : ℝ → ℝ} (hf : Continuous f) (hfg : f = symmetricDensity g) (hn : ∀ x, 0 ≤ f x)
    (hrate : Tendsto (fun t => rightPrimitive g t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2))) :
    Tendsto (fun s => (cutoffEnvelope hf (1 - s) - baselineQuadratic hf (1 - s)) / s ^ 3)
      (𝓝[>] 0) (𝓝 (1 / 24)) := by
  let E := fun s : ℝ => cutoffEnvelope hf (1 - s) - baselineQuadratic hf (1 - s)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hE : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt E (rightPrimitive g (s / 2)) s := by
    filter_upwards [hsmall] with s hs
    let t := s / 2
    have ht : t ∈ Icc 0 (1 / 2) := by dsimp [t]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hleft : -1 < -1 + t := by dsimp [t]; linarith [hs.1]
    have hord : -1 + t < t := by linarith
    have hright : t < 1 := by linarith [ht.2]
    have hm : leftPrimitive f t = rightPrimitive f t := by
      rw [hfg, (symmetric_primitives g ht).1, (symmetric_primitives g ht).2]
    have hb := matched_tail_budget hf hn (p := t) (q := t) ht.1 hord.le hright.le hm
    have h := derivativeAtTwoTails (densityCap_supp hf) hleft hord hright (b := 1 - s)
      (by dsimp [t]; ring) hb
    rw [(tail_readouts hf (fun x _ => hn x) hleft.le hord.le hright.le).2] at h
    have hd := (hasDerivAt_id s).const_sub 1
    convert (h.comp s hd).sub ((quadratic_hasDerivAt hf (1 - s)).comp s hd) using 1
    · rfl
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_id.mul hf).intervalIntegrable (μ := volume) 0 t)
        ((continuous_id.mul hf).intervalIntegrable t 1)
      have hM := symmetric_moment_difference hg ht
      rw [← hfg] at hM
      simp only [Pi.mul_apply, id_eq] at hadd
      dsimp [baselineMoment]
      linarith
  have hzero : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcH : ContinuousAt (cutoffEnvelope hf) ((fun t : ℝ => 1 - t) 0) := by
      simpa using (baseline_hasDerivAt hf hn (b := 1) (by norm_num)).continuousAt
    have hcQ : ContinuousAt (baselineQuadratic hf) ((fun t : ℝ => 1 - t) 0) :=
      (quadratic_hasDerivAt hf _).continuousAt
    have hcLin : ContinuousAt (fun t : ℝ => 1 - t) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    have hc : ContinuousAt E 0 := (hcH.comp hcLin).sub (hcQ.comp hcLin)
    have hz : E 0 = 0 := by simp [E, baselineQuadratic]
    simpa only [hz] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun s : ℝ => s ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.pow 3
  have hpow : ∀ᶠ s : ℝ in 𝓝[>] 0, HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s :=
    Eventually.of_forall fun s => by
      have h := (hasDerivAt_id s).pow 3
      change HasDerivAt (fun x : ℝ => x ^ 3) _ s at h
      simpa using h
  have hnz : ∀ᶠ s : ℝ in 𝓝[>] 0, 3 * s ^ 2 ≠ 0 :=
    hsmall.mono fun s hs => mul_ne_zero (by norm_num) (pow_ne_zero _ hs.1.ne')
  apply HasDerivAt.lhopital_zero_nhdsGT hE hpow hnz hzero hy
  have hscale : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := map_half_nhdsGT.le
  have hlim := (hrate.comp hscale).div_const 12
  convert hlim.congr' ?_ using 1
  · norm_num
  · filter_upwards [hsmall] with s hs
    change rightPrimitive g (s / 2) / (s / 2) ^ 2 / 12 =
      rightPrimitive g (s / 2) / (3 * s ^ 2)
    field_simp [hs.1.ne']
    ring

/-- With the fixed right-tail budget and the stated primitive and cubic coefficients, the
bounded ordinary-curvature cluster sets are precisely the closed intervals containing
one quarter in the nonnegative reals. All these intervals are realized by symmetric incoming
profiles, with the ordinary derivatives evaluated at the actual matched cutoffs. -/
theorem quadratic_cutoff_curvature_cluster_classification :
    let budget := fun f : ℝ → ℝ => ∫ x in (0 : ℝ)..1, f x
    let H := fun (f : ℝ → ℝ) (hf : Continuous f) =>
      envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) (densityCap hf) (budget f)
    let Q := fun (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) =>
      H f hf 1 + (∫ x in (0 : ℝ)..1, x * f x) * (b - 1) + budget f / 4 * (b ^ 2 - 1)
    let K := fun (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) =>
      (deriv (deriv (H f hf)) (1 - s) - budget f / 2) / s
    let qualifies := fun (f : ℝ → ℝ) (hf : Continuous f) =>
      (∀ x, 0 ≤ f x) ∧
      (∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < f (-1 + t) ∧ 0 < f t) ∧
      Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun s : ℝ => (H f hf (1 - s) - Q f hf (1 - s)) / s ^ 3)
        (𝓝[>] 0) (𝓝 (1 / 24)) ∧
      (∃ l u : ℝ, ∀ᶠ s in 𝓝[>] 0, l ≤ K f hf s ∧ K f hf s ≤ u)
    (∀ (f : ℝ → ℝ) (hf : Continuous f), qualifies f hf →
      ∃ l u : ℝ, 0 ≤ l ∧ l ≤ 1 / 4 ∧ 1 / 4 ≤ u ∧
        {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (K f hf)} = Icc l u) ∧
    (∀ l u : ℝ, 0 ≤ l → l ≤ 1 / 4 → 1 / 4 ≤ u →
      ∃ (f : ℝ → ℝ) (hf : Continuous f),
        qualifies f hf ∧
        (densityCap hf : Measure ℝ).real (Ioc 0 1) = budget f ∧
        (∀ b ∈ Ico (1 : ℝ) 2, H f hf b = Q f hf b) ∧
        (∀ t ∈ Ioo (0 : ℝ) (1 / 2), f (-1 + t) = f t) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          (densityCap hf : Measure ℝ).real (Ico (-1) (-1 + s / 2) ∪ Ioc (s / 2) 1) = budget f ∧
          DifferentiableAt ℝ (H f hf) (1 - s) ∧
          DifferentiableAt ℝ (deriv (H f hf)) (1 - s)) ∧
        {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (K f hf)} = Icc l u) := by
  dsimp only
  constructor
  · intro f hf h
    obtain ⟨hn, ⟨δ, hδ, hpos⟩, _, _, hcubic, hbdd⟩ := h
    exact necessary_curvature_interval hf hn hδ hpos hcubic hbdd
  · intro l u hl0 hl hu
    let g := DyadicPulse.g l u
    let k := DyadicPulse.kappa l u
    have hg : Continuous g := DyadicPulse.continuous_g hl0 hl hu
    have hcluster := DyadicPulse.cluster_kappa_eq hl0 hl hu
    have herr := DyadicPulse.primitive_bound_cubic hl0 hl hu
    let f := symmetricDensity g
    have harg : Continuous (fun x : ℝ => min |x + 1| |x|) :=
      ((continuous_id.add continuous_const).abs.min continuous_id.abs)
    have hf : Continuous f := hg.comp harg
    have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t := by
      rcases ht.eq_or_lt with rfl | h
      · exact (DyadicPulse.g_zero l u).ge
      · exact (DyadicPulse.g_pos hl0 hl hu h).le
    have hn : ∀ x, 0 ≤ f x := fun x => hnonneg _ (le_min (abs_nonneg _) (abs_nonneg _))
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
    have hrate := primitive_rate_of_cubic_error (g := g) herr
    have hleft : Tendsto (fun t => leftPrimitive f t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      apply hrate.congr'
      filter_upwards [hnear] with t ht
      rw [(symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).1]
    have hright : Tendsto (fun t => rightPrimitive f t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      apply hrate.congr'
      filter_upwards [hnear] with t ht
      rw [(symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).2]
    have hsymm (t : ℝ) (ht : t ∈ Ioo 0 (1 / 2)) : f (-1 + t) = f t := by
      dsimp only [f]
      rw [symmetric_at_left g ⟨ht.1.le, ht.2.le⟩, symmetric_at_right g ht.1.le]
    have hosc (s : ℝ) (hs : s ∈ Ioo 0 1) :
        (densityCap hf : Measure ℝ).real (Ico (-1) (-1 + s / 2) ∪ Ioc (s / 2) 1) =
          baselineBudget f ∧
        DifferentiableAt ℝ (cutoffEnvelope hf) (1 - s) ∧
        DifferentiableAt ℝ (deriv (cutoffEnvelope hf)) (1 - s) ∧
        curvatureExcess hf s = k (s / 2) := by
      let t := s / 2
      have ht : t ∈ Ioo 0 (1 / 2) := by dsimp [t]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hord : -1 + t < t := by linarith
      have hq : t < 1 := by linarith [ht.2]
      have hR : f t = g t := symmetric_at_right g ht.1.le
      have hL : f (-1 + t) = g t := (hsymm t ht).trans hR
      have hgpos : 0 < g t := DyadicPulse.g_pos hl0 hl hu ht.1
      have hposR : 0 < f t := hR.symm ▸ hgpos
      have hm : leftPrimitive f t = rightPrimitive f t :=
        (symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).1.trans
          (symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).2.symm
      have hsum : t + t = s := by dsimp [t]; ring
      obtain ⟨hfirst, hsecond, _⟩ := curvature_local hf hn hs.1 ht.1 hsum hord hq hposR hm
      refine ⟨matched_tail_budget hf hn ht.1.le hord.le hq.le hm, hfirst,
        hsecond.differentiableAt, ?_⟩
      rw [curvatureExcess, hsecond.deriv, add_sub_cancel_left, hL, hR]
      have hgEq : g t = 4 * t * k t := DyadicPulse.g_eq l u t
      have hsep : t - (-1 + t) = 1 := by ring
      rw [hsep, one_mul, show g t + g t = 2 * g t by ring, mul_div_mul_right _ _ hgpos.ne']
      rw [hgEq]
      dsimp [t]
      field_simp [hs.1.ne']
      ring
    have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
    have heq : curvatureExcess hf =ᶠ[𝓝[>] (0 : ℝ)] fun s => k (s / 2) :=
      hsmall.mono fun s hs => (hosc s hs).2.2.2
    have hKcluster : {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (curvatureExcess hf)} = Icc l u := by
      ext z
      change MapClusterPt z (𝓝[>] (0 : ℝ)) (curvatureExcess hf) ↔ z ∈ Icc l u
      rw [heq.mapClusterPt_iff, ← hcluster]
      change ClusterPt z (map (k ∘ fun s : ℝ => s / 2) (𝓝[>] 0)) ↔
        ClusterPt z (map k (𝓝[>] 0))
      rw [← map_map, map_half_nhdsGT]
    refine ⟨f, hf, ⟨hn, ⟨1 / 2, by norm_num, ?_⟩, hleft, hright,
      symmetric_cubic_rate hg hf rfl hn hrate, ⟨l, u, ?_⟩⟩, budget_readout hf hn,
      baseline_agrees hf hn, hsymm, ?_, hKcluster⟩
    · intro t ht
      have hR : f t = g t := symmetric_at_right g ht.1.le
      rw [hsymm t ht, hR]
      have hgt := DyadicPulse.g_pos hl0 hl hu ht.1
      exact ⟨hgt, hgt⟩
    · change ∀ᶠ s in 𝓝[>] (0 : ℝ), l ≤ curvatureExcess hf s ∧ curvatureExcess hf s ≤ u
      filter_upwards [heq] with s hs
      rw [hs]
      exact DyadicPulse.kappa_mem hl hu (s / 2)
    · intro s hs
      exact ⟨(hosc s hs).1, (hosc s hs).2.1, (hosc s hs).2.2.1⟩

end CostTransport.CutoffEnvelope
