/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanApproachingTail
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanApproachingTail
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Normed]
   utility: none
   digest: Control one moving subcritical rate in the three-gap critical mass. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanApproachingTail

open Filter Finset MeasureTheory Set
open scoped Topology

open NymanFiniteGapMovingDepth
open NymanHigherGapCorrections (higherRemainderMass)
open NymanTwoGapFixedTail (remainder_cons_sum remainder_zero_le_one remainder_cons_bound)
open NymanCriticalPairing
  (positiveRemainder_perm positiveRemainder_scale binomialWeight binomialWeight_one_le
    shifted_binomial_power_limit)
open NymanThreeGapSplitting
  (triangle simplexExp rate envelope homogeneous_pair_le homogeneous_triple_le
    moving_tail_limit_bound splitTripleGapVector splitTripleGapVector_rates critical_mass_from_gap_asymptotic)

private theorem geometric_shift_error {r C : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 ≤ C)
    (n : ℕ) (f : ℕ → ℝ) (hf : ∀ j < n, |f j - f 0| ≤ C * j) :
    |(1 - r) * (∑ j ∈ range n, r ^ j * (f j - f 0))| ≤ C * r / (1 - r) := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr'
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hm : (∑ j ∈ range n, (j : ℝ) * r ^ j) ≤ r / (1 - r) ^ 2 :=
    hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun j _ => by positivity)
  rw [abs_mul, abs_of_pos (sub_pos.mpr hr')]
  calc
    _ ≤ (1 - r) * ∑ j ∈ range n, r ^ j * |f j - f 0| := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr'.le)
      simpa [abs_mul, abs_of_nonneg (pow_nonneg hr _)] using
        (Finset.abs_sum_le_sum_abs (fun j => r ^ j * (f j - f 0)) (range n))
    _ ≤ (1 - r) * (C * ∑ j ∈ range n, (j : ℝ) * r ^ j) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr'.le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [show C * ((j : ℝ) * r ^ j) = r ^ j * (C * j) by ring]
      exact mul_le_mul_of_nonneg_left (hf j (mem_range.mp hj)) (pow_nonneg hr _)
    _ ≤ (1 - r) * (C * (r / (1 - r) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hc) (sub_nonneg.mpr hr'.le)
    _ = _ := by field_simp

private theorem geometric_terminal_mass_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {n : ℕ} (hn : 0 < n) : r ^ n ≤ 1 / ((n : ℝ) * (1 - r)) := by
  have hmul : (n : ℝ) * r ^ n ≤ ∑ j ∈ range n, r ^ j := by
    calc
      _ = ∑ _j ∈ range n, r ^ n := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j hj => pow_le_pow_of_le_one hr hr'.le (mem_range.mp hj).le
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < 1 - r := sub_pos.mpr hr'
  apply (le_div_iff₀ (mul_pos hn' hp)).mpr
  calc
    _ = ((n : ℝ) * r ^ n) * (1 - r) := by ring
    _ ≤ (∑ j ∈ range n, r ^ j) * (1 - r) :=
      mul_le_mul_of_nonneg_right hmul hp.le
    _ = 1 - r ^ n := geom_sum_mul_neg r n
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr _)

private theorem geometric_convolution_error {r C M e : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hc : 0 ≤ C) (n : ℕ) (f : ℕ → ℝ) (hf : ∀ j < n, |f j - f 0| ≤ C * j)
    (hf₀ : |f 0| ≤ M) (he : |e| ≤ 1) :
    |(1 - r) * ((∑ j ∈ range n, r ^ j * f j) + r ^ n * e) - f 0| ≤
      C * r / (1 - r) + r ^ n * (1 + M) := by
  have hrewrite : (1 - r) * ((∑ j ∈ range n, r ^ j * f j) + r ^ n * e) - f 0 =
      (1 - r) * (∑ j ∈ range n, r ^ j * (f j - f 0)) + r ^ n * ((1 - r) * e - f 0) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    linear_combination f 0 * geom_sum_mul_neg r n
  rw [hrewrite]
  have hend : |(1 - r) * e - f 0| ≤ 1 + M := by
    have hwe : |(1 - r) * e| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr'.le)]
      calc
        _ ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr'.le)
        _ ≤ 1 := by simpa using sub_le_self (1 : ℝ) hr
    have htriangle := abs_sub_le ((1 - r) * e) 0 (f 0)
    exact (by simpa using htriangle : |(1 - r) * e - f 0| ≤ |(1 - r) * e| + |f 0|).trans
      (add_le_add hwe hf₀)
  calc
    _ ≤ |(1 - r) * (∑ j ∈ range n, r ^ j * (f j - f 0))| +
          |r ^ n * ((1 - r) * e - f 0)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul (r ^ n), abs_of_nonneg (pow_nonneg hr _)]
      exact add_le_add (geometric_shift_error hr hr' hc n f hf)
        (mul_le_mul_of_nonneg_left hend (pow_nonneg hr _))

private theorem cons_order_increment_bound {r s M : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hs : 0 ≤ s) (hM : 0 ≤ M) (rates : List ℝ) (hpos : ∀ x ∈ rates, 0 ≤ x)
    (k : ℕ) (hbound : ∀ j < k,
      |positiveRemainder rates (j + 1) s - positiveRemainder rates j s| ≤ M)
    (j : ℕ) (hj : j < k) :
    |positiveRemainder (r :: rates) (j + 1) s - positiveRemainder (r :: rates) j s| ≤
      (M + 1) / (1 - r) := by
  let B := (M + 1) / (1 - r)
  have hp : 0 < 1 - r := sub_pos.mpr hr'
  have hB : B * (1 - r) = M + 1 := div_mul_cancel₀ _ hp.ne'
  have hBM : M + 1 ≤ B := by
    have hB₀ : 0 ≤ B := by dsimp [B]; positivity
    rw [← hB]
    nlinarith
  have step (n : ℕ) : positiveRemainder (r :: rates) (n + 1) s =
      positiveRemainder rates (n + 1) s + r * positiveRemainder (r :: rates) n s := by
    rw [positiveRemainder.eq_3]
  induction j with
  | zero =>
    have hpos' : ∀ x ∈ r :: rates, 0 ≤ x := by simpa using ⟨hr, hpos⟩
    have h₀ := positiveRemainder_nonneg rates hpos s hs 0
    have h₁ := positiveRemainder_nonneg (r :: rates) hpos' s hs 0
    have habs : |positiveRemainder rates 0 s -
        (1 - r) * positiveRemainder (r :: rates) 0 s| ≤ 1 := by
      have hA := remainder_zero_le_one rates s hpos hs
      have hB' := remainder_zero_le_one (r :: rates) s hpos' hs
      have hlo := mul_nonneg hp.le h₁
      have hhi : (1 - r) * positiveRemainder (r :: rates) 0 s ≤ 1 :=
        (mul_le_mul_of_nonneg_left hB' hp.le).trans (by simpa using sub_le_self (1 : ℝ) hr)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [step]
    calc
      _ = |(positiveRemainder rates 1 s - positiveRemainder rates 0 s) +
          (positiveRemainder rates 0 s - (1 - r) * positiveRemainder (r :: rates) 0 s)| := by
        congr 1
        ring
      _ ≤ M + 1 := (abs_add_le _ _).trans (add_le_add (hbound 0 hj) habs)
      _ ≤ B := hBM
  | succ j ih =>
    have hj' : j < k := by omega
    have hreshape : positiveRemainder (r :: rates) (j + 1 + 1) s -
        positiveRemainder (r :: rates) (j + 1) s =
        (positiveRemainder rates (j + 1 + 1) s - positiveRemainder rates (j + 1) s) +
        r * (positiveRemainder (r :: rates) (j + 1) s - positiveRemainder (r :: rates) j s) := by
      linear_combination step (j + 1) - step j
    rw [hreshape]
    calc
      _ ≤ |positiveRemainder rates (j + 1 + 1) s - positiveRemainder rates (j + 1) s| +
          r * |positiveRemainder (r :: rates) (j + 1) s - positiveRemainder (r :: rates) j s| := by
        simpa only [abs_mul, abs_of_nonneg hr] using (abs_add_le
          (positiveRemainder rates (j + 1 + 1) s - positiveRemainder rates (j + 1) s)
          (r * (positiveRemainder (r :: rates) (j + 1) s - positiveRemainder (r :: rates) j s)))
      _ ≤ M + r * B := add_le_add (hbound (j + 1) hj) (mul_le_mul_of_nonneg_left (ih hj') hr)
      _ ≤ B := by nlinarith

private theorem order_shift_bound (f : ℕ → ℝ) (M : ℝ) (k : ℕ)
    (hstep : ∀ j < k, |f (j + 1) - f j| ≤ M) (j : ℕ) (hj : j ≤ k) :
    |f (k - j) - f k| ≤ M * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ k := by omega
    have hlt : k - (j + 1) < k := by omega
    have hindex : k - (j + 1) + 1 = k - j := by omega
    have hstep' := hstep (k - (j + 1)) hlt
    rw [hindex, abs_sub_comm] at hstep'
    calc
      _ = |(f (k - (j + 1)) - f (k - j)) + (f (k - j) - f k)| := by
        congr 1
        ring
      _ ≤ M + M * j := (abs_add_le _ _).trans (add_le_add hstep' (ih hj'))
      _ = _ := by push_cast; ring

private theorem geometric_convolution_tendsto (r : ℕ → ℝ)
    (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k < 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop atTop)
    (f : ℕ → ℕ → ℝ) (e : ℕ → ℝ) {A M L : ℝ} (hA : 0 ≤ A)
    (hf₀ : ∀ k, |f k 0| ≤ M) (he : ∀ k, |e k| ≤ 1)
    (hf : ∀ k j, j < k → |f k j - f k 0| ≤ (A / ((k : ℝ) + 1)) * j)
    (hlim : Tendsto (fun k => f k 0) atTop (𝓝 L)) :
    Tendsto (fun k => (1 - r k) * ((∑ j ∈ range k, r k ^ j * f k j) + r k ^ k * e k))
      atTop (𝓝 L) := by
  let E (k : ℕ) := (A + (1 + M)) / ((k : ℝ) * (1 - r k))
  let S (k : ℕ) := (1 - r k) * ((∑ j ∈ range k, r k ^ j * f k j) + r k ^ k * e k)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      (hscale.inv_tendsto_atTop.const_mul (A + (1 + M)))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf₀ 0)
  have hB : ∀ᶠ k in atTop, |S k - f k 0| ≤ E k := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hp : 0 < 1 - r k := sub_pos.mpr (hr' k)
    have hcoef : A / ((k : ℝ) + 1) * r k / (1 - r k) ≤
        A / ((k : ℝ) * (1 - r k)) := by
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ hp.le
      calc
        _ ≤ A / ((k : ℝ) + 1) :=
          mul_le_of_le_one_right (div_nonneg hA (by positivity)) (hr' k).le
        _ ≤ A / (k : ℝ) := div_le_div_of_nonneg_left hA hk' (by linarith)
    have htail : r k ^ k * (1 + M) ≤ (1 + M) / ((k : ℝ) * (1 - r k)) := by
      calc
        _ ≤ (1 / ((k : ℝ) * (1 - r k))) * (1 + M) :=
          mul_le_mul_of_nonneg_right (geometric_terminal_mass_le (hr k) (hr' k) hk) (by positivity)
        _ = _ := by ring
    exact (geometric_convolution_error (hr k) (hr' k) (by positivity)
      k (f k) (hf k) (hf₀ k) (he k)).trans (by simpa only [E, add_div] using add_le_add hcoef htail)
  have hleft : Tendsto (fun k => f k 0 - E k) atTop (𝓝 L) := by simpa using hlim.sub hE
  have hright : Tendsto (fun k => f k 0 + E k) atTop (𝓝 L) := by simpa using hlim.add hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hright ?_ ?_
  · filter_upwards [hB] with k h
    have hh := (abs_le.mp h).1
    linarith
  · filter_upwards [hB] with k h
    have hh := (abs_le.mp h).2
    linarith

private theorem rate_first_order_bound (α : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, |rate α k - 1| * ((k : ℝ) + 1) ≤ A := by
  let g (k : ℕ) := ((k : ℝ) + 1) * (rate α k - 1)
  have h₁ : Tendsto (fun k : ℕ => (k : ℝ) * (rate α k - 1)) atTop (𝓝 α) := by
    simpa [rate] using NymanTwoGapSplitting.exp_rate_delta 1 α 0
  have h₂ : Tendsto (fun k : ℕ => rate α k - 1) atTop (𝓝 0) := by
    simpa [rate] using (NymanTwoGapSplitting.rate_tendsto 1 α).sub_const 1
  have hg : Tendsto g atTop (𝓝 α) := by
    simpa [g, add_mul] using h₁.add h₂
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto g hg).subset_closedBall 0
  refine ⟨max M 0, le_max_right _ _, fun k => ?_⟩
  have hk := hM ⟨k, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, show g k =
      ((k : ℝ) + 1) * (rate α k - 1) by rfl, abs_mul, abs_of_pos (by positivity)] at hk
  simpa only [mul_comm] using hk.trans (le_max_left M 0)

private theorem remainder_le_zero_spectral (rates : List ℝ)
    (hr : ∀ x ∈ rates, 0 ≤ x) (j : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    positiveRemainder rates j s ≤ positiveRemainder rates j 0 := by
  exact sub_nonneg.mp ((positiveRemainder_difference rates hr s hs j) ▸
    mul_nonneg hs (positiveRemainder_nonneg rates hr s hs (j + 1)))

private theorem triple_order_increment_bound (α β γ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k j : ℕ), j < k → ∀ (s : ℝ), 0 ≤ s →
      |positiveRemainder [rate α k, rate β k, rate γ k] (j + 1) s -
        positiveRemainder [rate α k, rate β k, rate γ k] j s| ≤ A * ((k : ℝ) + 1) := by
  obtain ⟨K, hK, hrate⟩ := rate_first_order_bound α
  let A := envelope β γ α + K * envelope α β γ
  refine ⟨A, add_nonneg (Real.exp_nonneg _) (mul_nonneg hK (Real.exp_nonneg _)), ?_⟩
  intro k j hj s hs
  let rates := [rate α k, rate β k, rate γ k]
  let pair := [rate β k, rate γ k]
  have hn : ∀ x ∈ rates, 0 ≤ x := by simp [rates, rate, Real.exp_nonneg]
  have hp : ∀ x ∈ pair, 0 ≤ x := by simp [pair, rate, Real.exp_nonneg]
  have hpair : positiveRemainder pair (j + 1) s ≤ ((k : ℝ) + 1) * envelope β γ α := by
    refine (remainder_le_zero_spectral pair hp (j + 1) s hs).trans ?_
    exact (homogeneous_pair_le β γ α (Nat.succ_le_of_lt hj)).trans
      (mul_le_mul_of_nonneg_right (by gcongr; exact_mod_cast Nat.succ_le_of_lt hj) (Real.exp_nonneg _))
  have htriple : positiveRemainder rates j s ≤ ((k : ℝ) + 1) ^ 2 * envelope α β γ := by
    refine (remainder_le_zero_spectral rates hn j s hs).trans ?_
    exact (homogeneous_triple_le α β γ hj.le).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (Real.exp_nonneg _))
  change |positiveRemainder rates (j + 1) s - positiveRemainder rates j s| ≤ _
  have hstep : positiveRemainder rates (j + 1) s =
      positiveRemainder pair (j + 1) s + rate α k * positiveRemainder rates j s := by
    dsimp [rates, pair]
    rw [positiveRemainder.eq_3]
  rw [hstep, show positiveRemainder pair (j + 1) s + rate α k * positiveRemainder rates j s -
      positiveRemainder rates j s = positiveRemainder pair (j + 1) s +
        (rate α k - 1) * positiveRemainder rates j s by ring]
  have hmul : |rate α k - 1| * positiveRemainder rates j s ≤
      K * ((k : ℝ) + 1) * envelope α β γ := by
    calc
      _ ≤ |rate α k - 1| * (((k : ℝ) + 1) ^ 2 * envelope α β γ) :=
        mul_le_mul_of_nonneg_left htriple (abs_nonneg _)
      _ = (|rate α k - 1| * ((k : ℝ) + 1)) * (((k : ℝ) + 1) * envelope α β γ) := by ring
      _ ≤ K * (((k : ℝ) + 1) * envelope α β γ) :=
        mul_le_mul_of_nonneg_right (hrate k) (mul_nonneg (by positivity) (Real.exp_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ |positiveRemainder pair (j + 1) s| +
        |(rate α k - 1) * positiveRemainder rates j s| := abs_add_le _ _
    _ ≤ ((k : ℝ) + 1) * envelope β γ α + K * ((k : ℝ) + 1) * envelope α β γ := by
      rw [abs_mul, abs_of_nonneg (positiveRemainder_nonneg pair hp s hs _),
        abs_of_nonneg (positiveRemainder_nonneg rates hn s hs _)]
      exact add_le_add hpair hmul
    _ = _ := by dsimp [A]; ring

private theorem fixed_tail_order_increment_bound (α β γ : ℝ) (tail : List ℝ)
    (ht : ∀ x ∈ tail, 0 ≤ x ∧ x < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k j : ℕ), j < k → ∀ (s : ℝ), 0 ≤ s →
      |positiveRemainder (tail ++ [rate α k, rate β k, rate γ k]) (j + 1) s -
        positiveRemainder (tail ++ [rate α k, rate β k, rate γ k]) j s| ≤
          A * ((k : ℝ) + 1) := by
  induction tail with
  | nil => simpa using triple_order_increment_bound α β γ
  | cons r tail ih =>
    have hr := ht r (List.mem_cons_self ..)
    have ht' (x : ℝ) (hx : x ∈ tail) := ht x (List.mem_cons_of_mem _ hx)
    obtain ⟨A, hA, hstep⟩ := ih ht'
    refine ⟨(A + 1) / (1 - r), div_nonneg (by linarith) (sub_nonneg.mpr hr.2.le), fun k j hj s hs => ?_⟩
    let rates := tail ++ [rate α k, rate β k, rate γ k]
    have hn : ∀ x ∈ rates, 0 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (ht' x hx).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact Real.exp_nonneg _
    refine (cons_order_increment_bound hr.1 hr.2 hs (by positivity) rates hn
      k (fun i hi => hstep k i hi s hs) j hj).trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.2.le)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem approaching_tail_limit (α β γ s : ℝ) (hs : 0 ≤ s) (tail : List ℝ)
    (ht : ∀ x ∈ tail, 0 ≤ x ∧ x < 1) (r : ℕ → ℝ)
    (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k < 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop atTop) :
    let P := reciprocalProduct tail (-1)
    let rates (k : ℕ) := tail ++ [rate α k, rate β k, rate γ k]
    let f (k : ℕ) := (1 - r k) * positiveRemainder (r k :: rates k) k s / ((k : ℝ) + 1) ^ 2
    Tendsto f atTop (𝓝 ((∫ x in triangle, simplexExp α β γ x) * P / (1 + s))) ∧
      ∀ k, 0 ≤ f k ∧ f k ≤ envelope α β γ * P := by
  let P := reciprocalProduct tail (-1)
  let rates (k : ℕ) := tail ++ [rate α k, rate β k, rate γ k]
  let W (k : ℕ) := ((k : ℝ) + 1) ^ 2
  let M := envelope α β γ * P
  let f (k j : ℕ) := positiveRemainder (rates k) (k - j) s / W k
  let e (k : ℕ) := positiveRemainder (r k :: rates k) 0 s / W k
  have hn (k : ℕ) : ∀ x ∈ rates k, 0 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (ht x hx).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact Real.exp_nonneg _
  have hn' (k : ℕ) : ∀ x ∈ r k :: rates k, 0 ≤ x := by simpa using ⟨hr k, hn k⟩
  have hW (k : ℕ) : 0 < W k := by dsimp [W]; positivity
  have hW1 (k : ℕ) : 1 ≤ W k := by
    dsimp [W]
    exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg k))
  obtain ⟨hlim, hP, hBound⟩ := moving_tail_limit_bound α β γ s hs tail ht
  obtain ⟨A, hA, hstep⟩ := fixed_tail_order_increment_bound α β γ tail ht
  have hM : 1 ≤ M := by
    have hE : 1 ≤ envelope α β γ := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le hE hP
  have hf₀ (k : ℕ) : |f k 0| ≤ M := by
    dsimp [f]
    rw [abs_of_nonneg (div_nonneg (positiveRemainder_nonneg _ (hn k) _ hs _) (hW k).le)]
    exact (div_le_iff₀ (hW k)).mpr (by simpa [rates, M, W, P] using hBound k k le_rfl)
  have he (k : ℕ) : |e k| ≤ 1 := by
    dsimp [e]
    rw [abs_of_nonneg (div_nonneg (positiveRemainder_nonneg _ (hn' k) _ hs _) (hW k).le)]
    exact (div_le_one (hW k)).mpr ((remainder_zero_le_one _ _ (hn' k) hs).trans (hW1 k))
  have hf (k j : ℕ) (hj : j < k) :
      |f k j - f k 0| ≤ (A / ((k : ℝ) + 1)) * j := by
    dsimp [f]
    rw [← sub_div, abs_div, abs_of_pos (hW k)]
    have hb := order_shift_bound (fun n => positiveRemainder (rates k) n s)
      (A * ((k : ℝ) + 1)) k (fun i hi => hstep k i hi s hs) j hj.le
    calc
      _ ≤ (A * ((k : ℝ) + 1) * j) / W k := div_le_div_of_nonneg_right hb (hW k).le
      _ = _ := by
        dsimp [W]
        field_simp
  have hw (k : ℕ) :
      (1 - r k) * ((∑ j ∈ Finset.range k, r k ^ j * f k j) + r k ^ k * e k) =
        (1 - r k) * positiveRemainder (r k :: rates k) k s / W k := by
    rw [remainder_cons_sum]
    simp only [f, e, add_div, Finset.sum_div, mul_div_assoc]
  refine ⟨(geometric_convolution_tendsto r hr hr' hscale f e hA hf₀ he hf ?_).congr hw, ?_⟩
  · simpa only [f, rates, P, W, Nat.sub_zero] using hlim 0
  · intro k
    have hp := sub_pos.mpr (hr' k)
    have hb : ∀ j ≤ k, positiveRemainder (rates k) j s ≤ M * W k := hBound k
    have hMw : 1 ≤ M * W k := one_le_mul_of_one_le_of_one_le hM (hW1 k)
    have h := remainder_cons_bound (hr k) (hr' k) hs (rates k) (hn k) hMw k hb k le_rfl
    refine ⟨div_nonneg (mul_nonneg hp.le (positiveRemainder_nonneg _ (hn' k) _ hs _)) (hW k).le, ?_⟩
    change (1 - r k) * positiveRemainder (r k :: rates k) k s / W k ≤ M
    apply (div_le_iff₀ (hW k)).2
    exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by field_simp [hp.ne'])

/-- The three splitting gaps, one moving tail rate, and the original fixed gaps. -/
noncomputable def approachingTripleGapVector {N : ℕ} (v α β γ : ℝ) (r : ℕ → ℝ)
    (q : Fin N → ℝ) (k : ℕ) : Fin (N + 3 + 1) → ℝ :=
  splitTripleGapVector v α β γ (Fin.cons (Real.sqrt (v * r k)) q) k

private theorem approaching_tail_normalized_gap {N : ℕ} {v : ℝ} (hv : 0 < v) (α β γ : ℝ)
    (q : Fin N → ℝ) (hq : ∀ j, (q j) ^ 2 < v) (s : ℝ) (hs : 0 ≤ s)
    (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k < 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop atTop) :
    let pg := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
    let f (k : ℕ) := (1 - r k) *
      positiveRemainder (List.ofFn fun j => (approachingTripleGapVector v α β γ r q k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1) ^ 2)
    Tendsto f atTop (𝓝 ((∫ x in triangle, simplexExp α β γ x) * pg / (1 + v * s))) ∧
      ∀ k, 0 ≤ f k ∧ f k ≤ envelope α β γ * pg := by
  let tail := List.ofFn fun j => (q j) ^ 2
  let scaled := tail.map (· / v)
  have hscaled : ∀ x ∈ scaled, 0 ≤ x ∧ x < 1 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨div_nonneg (sq_nonneg _) hv.le, (div_lt_one hv).2 (hq j)⟩
  have hscaleR (k : ℕ) :
      positiveRemainder (List.ofFn fun j => (approachingTripleGapVector v α β γ r q k j) ^ 2) k s =
        v ^ k * positiveRemainder (r k :: scaled ++ [rate α k, rate β k, rate γ k]) k (v * s) := by
    have hmap :
        (r k :: scaled ++ [rate α k, rate β k, rate γ k]).map (v * ·) =
          (v * r k :: tail) ++ [v * rate α k, v * rate β k, v * rate γ k] := by
      have hcancel (x : ℝ) : v * (x / v) = x := by field_simp [hv.ne']
      simp [scaled, List.map_append, List.map_map, Function.comp_def, hcancel]
    change positiveRemainder (List.ofFn fun j =>
      (splitTripleGapVector v α β γ (Fin.cons (Real.sqrt (v * r k)) q) k j) ^ 2) k s = _
    rw [splitTripleGapVector_rates hv.le]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Real.sq_sqrt (mul_nonneg hv.le (hr k))]
    have hp := List.perm_append_comm
      (l₁ := [v * rate α k, v * rate β k, v * rate γ k]) (l₂ := v * r k :: tail)
    rw [positiveRemainder_perm hp (by
      intro x hx
      obtain hx | hx := List.mem_append.mp hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact mul_nonneg hv.le (Real.exp_nonneg _)
      · obtain rfl | hx := List.mem_cons.mp hx
        · exact mul_nonneg hv.le (hr k)
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          positivity) s hs k]
    rw [← hmap, positiveRemainder_scale]
  have h := approaching_tail_limit α β γ (v * s) (mul_nonneg hv.le hs) scaled hscaled r hr hr' hscale
  have heq (k : ℕ) : (1 - r k) *
      positiveRemainder (List.ofFn fun j => (approachingTripleGapVector v α β γ r q k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1) ^ 2) =
      (1 - r k) * positiveRemainder (r k :: scaled ++ [rate α k, rate β k, rate γ k]) k (v * s) /
        ((k : ℝ) + 1) ^ 2 := by
    rw [hscaleR, mul_left_comm]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hv.ne')
  refine ⟨h.1.congr (fun k => (heq k).symm), ?_⟩
  intro k
  dsimp only
  rw [heq k]
  exact h.2 k

/-- A tail rate with a sublinear geometric shift preserves the triangular factor. -/
theorem threeGapSplitting_approachingTail_critical_limit (m N : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hcrit : b * v = 1) (d : ℕ) {depthTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hdt : ∀ u ∈ depthTail, u < b) (α β γ : ℝ) (q : Fin N → ℝ)
    (hq : ∀ j, (q j) ^ 2 < v) (r : ℕ → ℝ)
    (hr : ∀ k, 0 ≤ r k) (hr' : ∀ k, r k < 1)
    (hscale : Tendsto (fun k : ℕ => (k : ℝ) * (1 - r k)) atTop atTop) :
    let C := (a ^ m)⁻¹ * b ^ (N + 3) * reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * 2)
    Tendsto (fun k : ℕ => (1 - r k) *
      higherRemainderMass m k (N + 3) a (approachingTripleGapVector v α β γ r q k) /
      (k : ℝ) ^ (d + 2)) atTop
      (𝓝 (b * C * (2 * ∫ x in triangle, simplexExp α β γ x))) := by
  have hb₀ : 0 ≤ b := depthRates_nonneg m ha b (hdepth.mem_iff.mpr (by simp [List.replicate_succ]))
  have hb : 0 < b := lt_of_le_of_ne hb₀ (fun h => by simp [← h] at hcrit)
  have hv : 0 < v := pos_of_mul_pos_right (hcrit ▸ zero_lt_one) hb.le
  have hdt' (u : ℝ) (hu : u ∈ depthTail) : 0 ≤ u ∧ u < b :=
    ⟨depthRates_nonneg m ha u (hdepth.mem_iff.mpr (List.mem_append_right _ hu)), hdt u hu⟩
  let n := N + 3
  let p := approachingTripleGapVector v α β γ r q
  let P := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
  let D := reciprocalProduct (depthTail.map (· / b)) (-1)
  let I := ∫ x in triangle, simplexExp α β γ x
  let C := (a ^ m)⁻¹ * b ^ (N + 3) * D * P / (Real.sqrt b * (d.factorial : ℝ) * 2)
  let B := (a ^ m)⁻¹ * b ^ (n + 1) * D * (I * P) / Real.sqrt b
  have hm : Tendsto (fun k => (1 - r k) * higherRemainderMass m k n a (p k) /
      (binomialWeight d (n + k + 1) * ((k : ℝ) + 1) ^ 2)) atTop (𝓝 B) :=
    critical_mass_from_gap_asymptotic m n ha hb hcrit d hdepth hdt' p (fun k => 1 - r k)
      (I * P) (envelope α β γ * P)
      (fun s hs => approaching_tail_normalized_gap hv α β γ q hq s hs r hr hr' hscale)
  have hratio : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    rw [add_zero] at ht
    refine ht.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have h := (hm.mul (shifted_binomial_power_limit d (n + 1))).mul (hratio.pow 2)
  rw [one_pow, mul_one] at h
  have hvalue : B * (d.factorial : ℝ)⁻¹ = b * C * (2 * I) := by
    dsimp [B, C, n]
    rw [pow_succ b (N + 3)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hvalue] at h
  exact h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hb0 : binomialWeight d (n + k + 1) ≠ 0 :=
      (zero_lt_one.trans_le (binomialWeight_one_le _ _)).ne'
    change _ = (1 - r k) * higherRemainderMass m k n a (p k) / (k : ℝ) ^ (d + 2)
    rw [show k + (n + 1) = n + k + 1 by omega, pow_add]
    field_simp [hk0, hb0])

end D5.S3.Analytic.ShiftedXiPoisson.NymanApproachingTail
