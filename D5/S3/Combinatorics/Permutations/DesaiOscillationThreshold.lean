/- GID: D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/DesaiOscillationThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The scaled two-cycle oscillation has the near-full critical profile and vanishes above that window. -/

import D5.S3.Combinatorics.Permutations.DesaiFiniteOverlap

/-!
The statistic is the signed, truncated hypergeometric expectation from Proposition 17.2 of
Aryan Desai, arXiv:2612.04448v1. The limits concern sequences with eventually
`2 ≤ k ≤ n ≤ 2 * k`, the near-full range of Remark 1.11.
-/

/-! ## The low-overlap tail and the truncated weight -/
section

open Finset Filter
open scoped BigOperators Topology

namespace DesaiSmallOverlapTail

open DesaiSplitPairProbe.Pairing (samples mem_samples card_samples sampleMean)
open DesaiOverlapMoments (eventMass)

noncomputable section

variable {n k : ℕ}

/-- Uniform lower-tail probability, including the strict real threshold. -/
private theorem low_overlap_tail (B : Finset (Fin n)) (hB : B.card = k)
    (hk : k ≤ n) (hh : n ≤ 2 * k) :
    eventMass n k (fun s => ((s ∩ B).card : ℝ) < (n : ℝ) / 8) ≤
      (81 / 128 : ℝ) ^ (k / 4) := by
  have hMarkov :
      (2 : ℝ) ^ (k - k / 4) *
          eventMass n k (fun s => ((s ∩ B).card : ℝ) < (n : ℝ) / 8) ≤
        sampleMean k (fun s => (2 : ℝ) ^ (B \ s).card) := by
    rw [← sampleMean_indicator, sampleMean, sampleMean, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro s hs
    split
    · rename_i hm
      rw [mul_one]
      apply pow_le_pow_right₀ (by norm_num)
      have hmNat : 8 * (s ∩ B).card < n := by
        exact_mod_cast (show 8 * ((s ∩ B).card : ℝ) < (n : ℝ) by linarith)
      rw [card_sdiff, hB]
      omega
    · simp
  have hPower : (3 / 2 : ℝ) ^ k ≤ (81 / 128 : ℝ) ^ (k / 4) *
      (2 : ℝ) ^ (k - k / 4) := by
    have hExp : k - k / 4 = 3 * (k / 4) + k % 4 := by omega
    rw [hExp, pow_add (2 : ℝ), pow_mul (2 : ℝ)]
    calc
      _ = (3 / 2 : ℝ) ^ (4 * (k / 4) + k % 4) := by congr 1; omega
      _ = ((81 / 128 : ℝ) * (2 : ℝ) ^ 3) ^ (k / 4) * (3 / 2 : ℝ) ^ (k % 4) := by
        rw [pow_add, pow_mul]
        norm_num
      _ = (81 / 128 : ℝ) ^ (k / 4) * ((2 : ℝ) ^ 3) ^ (k / 4) *
          (3 / 2 : ℝ) ^ (k % 4) := by
        rw [mul_pow]
      _ ≤ (81 / 128 : ℝ) ^ (k / 4) * ((2 : ℝ) ^ 3) ^ (k / 4) *
          (2 : ℝ) ^ (k % 4) := by
        gcongr
        norm_num
      _ = _ := by ring
  have h := hMarkov.trans ((miss_exponential_moment B hB hk hh).trans hPower)
  exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) (by positivity)

/-- A bound uniform over the full near-half-to-full range. -/
private theorem low_overlap_tail_uniform (B : Finset (Fin n)) (hB : B.card = k)
    (hk : k ≤ n) (hh : n ≤ 2 * k) :
    eventMass n k (fun s => ((s ∩ B).card : ℝ) < (n : ℝ) / 8) ≤
      (81 / 128 : ℝ) ^ (n / 8) :=
  (low_overlap_tail B hB hk hh).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- Even after multiplication by the global quadratic bound on the weight,
the uniform tail envelope vanishes. -/
private theorem quadratic_envelope_tendsto_zero :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8))
      atTop (𝓝 0) := by
  let r : ℝ := 81 / 128
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr₀ hr₁
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr₀ hr₁
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  have hlim : Tendsto (fun q : ℕ => 65 * ((q : ℝ) + 1)^2 * r^q) atTop (𝓝 0) := by
    have h := ((h₂.add (h₁.const_mul 2)).add h₀).const_mul (65 : ℝ)
    convert h using 1
    · ext q
      simp only [pow_one]
      ring
    · norm_num
  have hd : Tendsto (fun n : ℕ => n / 8) atTop atTop :=
    Nat.tendsto_div_const_atTop (by decide)
  apply squeeze_zero (fun n => by positivity) _ (hlim.comp hd)
  intro n
  have hn : (n : ℝ) ≤ 8 * ((n / 8 : ℕ) : ℝ) + 7 := by
    exact_mod_cast (show n ≤ 8 * (n / 8) + 7 by omega)
  have hsq : 1 + (n : ℝ)^2 ≤ 65 * (((n / 8 : ℕ) : ℝ) + 1)^2 := by
    have hh : (n : ℝ)^2 ≤ (8 * (((n / 8 : ℕ) : ℝ) + 1))^2 := by
      gcongr
      linarith
    nlinarith only [hh, show 0 ≤ ((n / 8 : ℕ) : ℝ) by positivity,
      sq_nonneg ((n / 8 : ℕ) : ℝ)]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)


/-- The integer overlap weight in the prospective threshold proof, with zero
weight on the two exceptional overlap sizes. -/
private def weight (k m : ℕ) : ℝ :=
  if 2 ≤ m then DesaiQ174Probe.weightReal k m else 0

/-- Global bound for the actual truncated weight, including m = 0 and m = 1. -/
private theorem weight_bounds {k m : ℕ} (hmk : m ≤ k) :
    0 ≤ weight k m ∧ weight k m ≤ 1 + (k : ℝ)^2 := by
  unfold weight
  split
  · rename_i hm
    have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have ha : 0 ≤ (k : ℝ) - m := by linarith
    have hprod : 0 ≤ ((k : ℝ) - m) * ((k : ℝ) - m - 1) := by
      by_cases heq : m = k
      · simp [heq]
      · have hc : (m : ℝ) + 1 ≤ k := by
          exact_mod_cast (show m + 1 ≤ k by omega)
        exact mul_nonneg ha (by linarith)
    have hprod_le : ((k : ℝ) - m) * ((k : ℝ) - m - 1) ≤ (k : ℝ)^2 := by
      calc
        _ ≤ ((k : ℝ) - m) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) ha
        _ ≤ _ := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hprod₂ : ((k : ℝ) - m) * ((m : ℝ) + k) ≤ (k : ℝ)^2 := by
      nlinarith only [sq_nonneg (m : ℝ)]
    have hd₁ : (4 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    have hd₂ : (4 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 2) := by
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    have hterm₁ : 2 * ((k : ℝ) - m) * ((k : ℝ) - m - 1) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ (k : ℝ)^2 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left hd₁ (show 0 ≤ (k : ℝ)^2 / 2 by positivity)
      linarith only [h, hprod_le]
    have hterm₂ : 2 * ((k : ℝ) - m) * ((m : ℝ) + k) /
        ((m : ℝ) * ((m : ℝ) + 2)) ≤ (k : ℝ)^2 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left hd₂ (show 0 ≤ (k : ℝ)^2 / 2 by positivity)
      linarith only [h, hprod₂]
    have hterm₀ : (m : ℝ) / ((m : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    unfold DesaiQ174Probe.weightReal
    rw [add_div, add_div, div_div, div_div]
    constructor
    · have h₁ : 0 ≤ 2 * ((k : ℝ) - m) * ((k : ℝ) - m - 1) := by
        linarith only [hprod]
      positivity
    · linarith only [hterm₀, hterm₁, hterm₂]
  · constructor <;> positivity

/-- The low-overlap contribution to the actual L1 weight error is bounded by
the quadratic-weighted event mass, for any reference overlap at most k. -/
private theorem low_overlap_weight_error_le (B : Finset (Fin n)) (hk : k ≤ n)
    (m₀ : ℕ) (hm₀ : m₀ ≤ k) :
    sampleMean k (fun s => if ((s ∩ B).card : ℝ) < (n : ℝ) / 8 then
      |weight k (s ∩ B).card - weight k m₀| else 0) ≤
      (1 + (n : ℝ)^2) * eventMass n k
        (fun s => ((s ∩ B).card : ℝ) < (n : ℝ) / 8) := by
  rw [← sampleMean_indicator, sampleMean, sampleMean, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro s hs
  split
  · simp only [mul_one]
    have hm : (s ∩ B).card ≤ k :=
      (card_le_card inter_subset_left).trans_eq (mem_samples.mp hs)
    have hsample := weight_bounds hm
    have href := weight_bounds hm₀
    have hsq : (k : ℝ)^2 ≤ (n : ℝ)^2 := by
      gcongr
    rw [abs_le]
    constructor <;> linarith only [hsample.1, hsample.2, href.1, href.2, hsq]
  · simp

end

end DesaiSmallOverlapTail

end

/-! ## The complementary overlap series in the critical window -/

section

open Filter Finset
open scoped BigOperators Topology

namespace DesaiCriticalPoissonKernel

open DesaiSplitPairProbe.Pairing (overlapSign parityKernel parityKernel_compl sampleMean)
open DesaiOverlapMoments (overlap_binomial_moment)

variable {n c : ℕ}

/-- The binomial moment for the intersection of two uniform size-c subsets. -/
private noncomputable def overlapBinomialMoment (n c r : ℕ) : ℝ :=
  (c.choose r : ℝ) * ((c.descFactorial r : ℝ) / (n.descFactorial r : ℝ))

private theorem overlapBinomialMoment_eq_prod (n c r : ℕ) :
    overlapBinomialMoment n c r =
      (∏ i ∈ range r, ((c - i : ℕ) : ℝ) ^ 2 / ((n - i : ℕ) : ℝ)) /
        (r.factorial : ℝ) := by
  have hChoose : (c.descFactorial r : ℝ) = (r.factorial : ℝ) * (c.choose r : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose c r
  have hFact : (r.factorial : ℝ) ≠ 0 := by positivity
  have hChoose' : (c.choose r : ℝ) = (c.descFactorial r : ℝ) / (r.factorial : ℝ) := by
    apply (eq_div_iff hFact).2
    rw [hChoose, mul_comm]
  rw [overlapBinomialMoment, hChoose', Finset.prod_div_distrib, Finset.prod_pow]
  simp only [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range]
  ring

/-- Each falling-factorial ratio is bounded by its value at index zero. -/
private theorem overlap_ratio_le {i : ℕ} (hi : i < c) (hc : c ≤ n) :
    ((c - i : ℕ) : ℝ) ^ 2 / ((n - i : ℕ) : ℝ) ≤ (c : ℝ) ^ 2 / n := by
  have hn : i < n := hi.trans_le hc
  have hcn : (c : ℝ) ≤ n := by exact_mod_cast hc
  have hin : (i : ℝ) < n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := (Nat.cast_nonneg i).trans_lt hin
  have hic : (i : ℝ) ≤ c := by exact_mod_cast hi.le
  have hSlope : ((c : ℝ) - i) / ((n : ℝ) - i) ≤ (c : ℝ) / n := by
    apply (div_le_div_iff₀ (sub_pos.mpr hin) hnPos).2
    nlinarith only [mul_le_mul_of_nonneg_left hcn (Nat.cast_nonneg (α := ℝ) i)]
  rw [Nat.cast_sub hi.le, Nat.cast_sub hn.le, pow_two, mul_div_assoc, pow_two, mul_div_assoc]
  exact mul_le_mul (by linarith) hSlope (by positivity) (by positivity)

private theorem overlapBinomialMoment_nonneg (n c r : ℕ) :
    0 ≤ overlapBinomialMoment n c r := by
  unfold overlapBinomialMoment
  positivity

/-- The exact bound on each moment includes the zero terms beyond c. -/
private theorem overlapBinomialMoment_le (hc : c ≤ n) (r : ℕ) :
    overlapBinomialMoment n c r ≤ ((c : ℝ) ^ 2 / n) ^ r / (r.factorial : ℝ) := by
  by_cases hr : r ≤ c
  · rw [overlapBinomialMoment_eq_prod]
    gcongr
    calc
      _ ≤ ∏ _i ∈ range r, (c : ℝ) ^ 2 / n :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i hi => overlap_ratio_le ((mem_range.mp hi).trans_le hr) hc)
      _ = _ := by rw [Finset.prod_const, card_range]
  · have hZero := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)
    rw [overlapBinomialMoment, hZero, Nat.cast_zero, zero_mul]
    positivity

private theorem sampleMean_sum {ι : Type*} (I : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    sampleMean c (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, sampleMean c (f i) := by
  simp only [sampleMean, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

private theorem sampleMean_congr {f g : Finset (Fin n) → ℝ}
    (h : ∀ s, s ∈ DesaiSplitPairProbe.Pairing.samples c → f s = g s) :
    sampleMean c f = sampleMean c g := by
  rw [sampleMean, sampleMean, Finset.sum_congr rfl h]

private theorem neg_one_pow_eq_sum (j c : ℕ) (hj : j ≤ c) :
    (-1 : ℝ) ^ j = ∑ r ∈ range (c + 1), (-2 : ℝ) ^ r * (j.choose r : ℝ) := by
  calc
    (-1 : ℝ) ^ j = ∑ r ∈ range (j + 1), (-2 : ℝ) ^ r * (j.choose r : ℝ) := by
      simpa only [one_pow, mul_one, show (-2 : ℝ) + 1 = -1 by norm_num] using
        add_pow (-2 : ℝ) 1 j
    _ = ∑ r ∈ range (c + 1), (-2 : ℝ) ^ r * (j.choose r : ℝ) := by
      refine Finset.sum_subset (range_mono (by omega)) (fun r _ hr => ?_)
      have hjr : j < r := by simpa using hr
      simp [Nat.choose_eq_zero_of_lt hjr]

/-- The exact binomial expansion of the complementary overlap parity mean. -/
private theorem sampleMean_overlapSign_eq_sum (B : Finset (Fin n)) (hB : B.card = c) (hc : c ≤ n) :
    sampleMean c (overlapSign B) =
      ∑ r ∈ range (c + 1), (-2 : ℝ) ^ r * overlapBinomialMoment n c r := by
  calc
    sampleMean c (overlapSign B) =
        sampleMean c (fun s => ∑ r ∈ range (c + 1),
          (-2 : ℝ) ^ r * ((s ∩ B).card.choose r : ℝ)) := by
      apply sampleMean_congr
      intro s _
      have hj : (s ∩ B).card ≤ c := (card_le_card inter_subset_right).trans_eq hB
      exact neg_one_pow_eq_sum _ _ hj
    _ = ∑ r ∈ range (c + 1), (-2 : ℝ) ^ r * overlapBinomialMoment n c r := by
      rw [sampleMean_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [show sampleMean c (fun s => (-2 : ℝ) ^ r * ((s ∩ B).card.choose r : ℝ)) =
          (-2 : ℝ) ^ r * sampleMean c (fun s => ((s ∩ B).card.choose r : ℝ)) by
        simp only [sampleMean, ← Finset.mul_sum, mul_div_assoc]]
      rw [overlap_binomial_moment B hc, hB, overlapBinomialMoment]

/-- The signed expansion has finite support and extends to a topological sum. -/
private theorem sampleMean_overlapSign_eq_tsum (B : Finset (Fin n)) (hB : B.card = c) (hc : c ≤ n) :
    sampleMean c (overlapSign B) = ∑' r, (-2 : ℝ) ^ r * overlapBinomialMoment n c r := by
  rw [sampleMean_overlapSign_eq_sum B hB hc]
  symm
  apply tsum_eq_sum
  intro r hr
  have hcr : c < r := by simpa using hr
  simp [overlapBinomialMoment, Nat.choose_eq_zero_of_lt hcr]

private theorem tendsto_c_atTop_of_pos {c : ℕ → ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hScale : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n) atTop (𝓝 lam)) :
    Tendsto c atTop atTop := by
  refine tendsto_atTop.2 (fun k => ?_)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hScale.eventually_const_lt (show lam / 2 < lam by linarith),
    hN.eventually_ge_atTop ((k : ℝ) ^ 2 / (lam / 2)), eventually_gt_atTop (0 : ℕ)]
    with n hnScale hnLarge hnPos
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hnPos
  have hLower := (lt_div_iff₀ hnReal).mp hnScale
  have hUpper := (div_le_iff₀ (show 0 < lam / 2 by positivity)).mp hnLarge
  by_contra! hk
  have hkReal : (c n : ℝ) ≤ k := by exact_mod_cast hk.le
  have hSquare := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (c n)) hkReal 2
  linarith only [hLower, hUpper, hSquare]

private theorem tendsto_overlap_ratio {c : ℕ → ℕ} {lam : ℝ}
    (hcTop : Tendsto c atTop atTop)
    (hScale : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n) atTop (𝓝 lam)) (i : ℕ) :
    Tendsto (fun n : ℕ => ((c n - i : ℕ) : ℝ) ^ 2 / ((n - i : ℕ) : ℝ)) atTop (𝓝 lam) := by
  have hnReal : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcReal : Tendsto (fun n : ℕ => (c n : ℝ)) atTop atTop := hnReal.comp hcTop
  have hNum : Tendsto (fun n : ℕ => 1 - (i : ℝ) / c n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (i : ℝ))).div_atTop hcReal)
  have hDen : Tendsto (fun n : ℕ => 1 - (i : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (i : ℝ))).div_atTop hnReal)
  have hFactored : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n *
      (1 - (i : ℝ) / c n) ^ 2 / (1 - (i : ℝ) / n)) atTop (𝓝 lam) := by
    simpa only [Pi.div_def, one_pow, mul_one, div_one] using (hScale.mul (hNum.pow 2)).div hDen one_ne_zero
  apply hFactored.congr'
  filter_upwards [hcTop.eventually_gt_atTop i, eventually_gt_atTop i] with n hiC hiN
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : (c n : ℝ) ≠ 0 := by exact_mod_cast (show c n ≠ 0 by omega)
  have hi : (n : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hiN.ne')
  rw [Nat.cast_sub hiC.le, Nat.cast_sub hiN.le]
  field_simp

/-- Each fixed binomial moment converges, including when the scale tends to zero. -/
private theorem tendsto_overlapBinomialMoment {c : ℕ → ℕ} {lam : ℝ} (hc : ∀ n, c n ≤ n)
    (hlam : 0 ≤ lam) (hScale : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n) atTop (𝓝 lam))
    (r : ℕ) :
    Tendsto (fun n : ℕ => overlapBinomialMoment n (c n) r) atTop
      (𝓝 (lam ^ r / (r.factorial : ℝ))) := by
  rcases eq_or_lt_of_le hlam with hZero | hPos
  · subst lam
    cases r with
    | zero => simp [overlapBinomialMoment]
    | succ r =>
      have hBound := (hScale.pow (r + 1)).div_const (r.succ.factorial : ℝ)
      simp only [zero_pow (Nat.succ_ne_zero r), zero_div] at hBound ⊢
      exact squeeze_zero (fun n => overlapBinomialMoment_nonneg n (c n) r.succ)
        (fun n => overlapBinomialMoment_le (hc n) r.succ) hBound
  · have hcTop := tendsto_c_atTop_of_pos hPos hScale
    have hProd := tendsto_finsetProd (range r) (fun i _ => tendsto_overlap_ratio hcTop hScale i)
    simpa only [overlapBinomialMoment_eq_prod, Finset.prod_const, card_range] using
      hProd.div_const (r.factorial : ℝ)

/-- A bound on c²/n gives a factorial majorant uniform in the summation index. -/
private theorem norm_signedOverlapTerm_le (hc : c ≤ n) {bound : ℝ} (hBound : (c : ℝ) ^ 2 / n ≤ bound)
    (r : ℕ) :
    ‖(-2 : ℝ) ^ r * overlapBinomialMoment n c r‖ ≤ (2 * bound) ^ r / (r.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (overlapBinomialMoment_nonneg _ _ _), mul_pow]
  calc
    _ ≤ 2 ^ r * (((c : ℝ) ^ 2 / n) ^ r / (r.factorial : ℝ)) := by
      gcongr
      exact overlapBinomialMoment_le hc r
    _ ≤ _ := by
      rw [mul_div_assoc]
      gcongr

/-- Tannery's theorem applied to the signed binomial-moment series. -/
private theorem tendsto_overlapParitySeries {c : ℕ → ℕ} {lam : ℝ} (hc : ∀ n, c n ≤ n)
    (hlam : 0 ≤ lam) (hScale : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ∑' r, (-2 : ℝ) ^ r * overlapBinomialMoment n (c n) r)
      atTop (𝓝 (Real.exp (-2 * lam))) := by
  have hTerm (r : ℕ) : Tendsto (fun n : ℕ => (-2 : ℝ) ^ r * overlapBinomialMoment n (c n) r)
      atTop (𝓝 ((-2 * lam) ^ r / (r.factorial : ℝ))) := by
    simpa only [mul_pow, mul_div_assoc] using
      (tendsto_overlapBinomialMoment hc hlam hScale r).const_mul ((-2 : ℝ) ^ r)
  have hMajorant : ∀ᶠ n : ℕ in atTop, ∀ r,
      ‖(-2 : ℝ) ^ r * overlapBinomialMoment n (c n) r‖ ≤
        (2 * (lam + 1)) ^ r / (r.factorial : ℝ) := by
    filter_upwards [hScale.eventually_lt_const (show lam < lam + 1 by linarith)] with n hn r
    exact norm_signedOverlapTerm_le (hc n) hn.le r
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (2 * (lam + 1))) hTerm hMajorant

end DesaiCriticalPoissonKernel

end

/-! ## The oscillation term of Proposition 17.2 and its two limits -/

section

open Filter Finset
open scoped BigOperators Topology

namespace DesaiOscillationThreshold

open DesaiSplitPairProbe (Pairing)
open DesaiSplitPairProbe.Pairing
  (samples mem_samples card_samples sampleMean sampleMean_overlap sampleMean_pairOverlap
    overlapSign parityKernel parityKernel_compl)
open DesaiSmallOverlapTail (weight)
open DesaiOverlapMoments (overlap_mean overlap_second_moment)
open DesaiQ174Probe (weightReal splitProbability twoSplitProbability)

noncomputable section

variable {n k c : ℕ}

/-- The coefficient of `P` in Proposition 17.2, with `a = k - m`. -/
private def coefficient (k m : ℕ) : ℝ :=
  let a := (k : ℝ) - m
  (m : ℝ) * (m - 1 : ℝ) +
    2 * a * (a - 1) * (m - 1 : ℝ) / (m + 1 : ℝ) +
    2 * a * (m + k : ℝ) * (m - 1 : ℝ) / m

private theorem coefficient_weight (k m : ℕ) (hm : 2 ≤ m) :
    coefficient k m / (((m : ℝ) - 1) * (m + 2)) = weight k m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [DesaiSmallOverlapTail.weight, ite_eq_left hm]
  unfold coefficient weightReal
  have h₁ : (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The hypergeometric probability of overlap `m` for the two size-`k` samples. -/
private def overlapProbability (n k m : ℕ) : ℝ :=
  (k.choose m : ℝ) * ((n - k).choose (k - m) : ℝ) / (n.choose k : ℝ)

/-- The literal weighted expectation inside Proposition 17.2. -/
private def weightedOverlap (n k : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), (if 2 ≤ m then
    (-1 : ℝ) ^ m * (coefficient k m / (((m : ℝ) - 1) * (m + 2))) else 0) *
    overlapProbability n k m

/-- The quantity subtracted from `g_k^sm(n)` in Proposition 17.2. -/
def oscillation (n k : ℕ) : ℝ :=
  weightedOverlap n k / ((n : ℝ) * ((n : ℝ) - 1))

private theorem scaled_oscillation_eq_weightedOverlap (hn : 2 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * oscillation n k = weightedOverlap n k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  exact mul_div_cancel₀ _ h

private theorem weightedOverlap_eq_weight_sum (n k : ℕ) :
    weightedOverlap n k = ∑ m ∈ range (k + 1),
      (-1 : ℝ) ^ m * weight k m * overlapProbability n k m := by
  unfold weightedOverlap
  apply sum_congr rfl
  intro m _
  by_cases hm : 2 ≤ m
  · rw [ite_eq_left hm, coefficient_weight k m hm]
  · simp [hm, DesaiSmallOverlapTail.weight]

private theorem weightedOverlap_eq_sampleMean (B : Finset (Fin n)) (hB : B.card = k) :
    weightedOverlap n k =
      sampleMean k (fun s => overlapSign B s * weight k (s ∩ B).card) := by
  rw [weightedOverlap_eq_weight_sum]
  unfold overlapSign
  rw [sampleMean_overlap B k (fun m => (-1 : ℝ) ^ m * weight k m)]
  simp [hB, overlapProbability]

private theorem sampleMean_mono {f g : Finset (Fin n) → ℝ}
    (h : ∀ s ∈ samples k, f s ≤ g s) : sampleMean k f ≤ sampleMean k g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem sampleMean_add (f g : Finset (Fin n) → ℝ) :
    sampleMean k (fun s => f s + g s) = sampleMean k f + sampleMean k g := by
  simp [sampleMean, sum_add_distrib, add_div]

private theorem sampleMean_sub (f g : Finset (Fin n) → ℝ) :
    sampleMean k (fun s => f s - g s) = sampleMean k f - sampleMean k g := by
  simp [sampleMean, sum_sub_distrib, sub_div]

private theorem sampleMean_mul (a : ℝ) (f : Finset (Fin n) → ℝ) :
    sampleMean k (fun s => a * f s) = a * sampleMean k f := by
  simp [sampleMean, ← Finset.mul_sum, mul_div_assoc]

private theorem sampleMean_const (hk : k ≤ n) (a : ℝ) :
    sampleMean k (fun _ : Finset (Fin n) => a) = a := by
  have h : (0 : ℝ) < (samples (α := Fin n) k).card := by
    rw [card_samples, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk
  rw [sampleMean, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h.ne']

private theorem abs_sampleMean_le (f : Finset (Fin n) → ℝ) :
    |sampleMean k f| ≤ sampleMean k (fun s => |f s|) := by
  rw [sampleMean, sampleMean, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem sampleMean_abs_sq_le (hk : k ≤ n) (f : Finset (Fin n) → ℝ) :
    (sampleMean k (fun s => |f s|)) ^ 2 ≤ sampleMean k (fun s => (f s)^2) := by
  let S := samples (α := Fin n) k
  have hS : (0 : ℝ) < S.card := by
    dsimp [S]
    rw [card_samples, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun s => |f s|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  change ((∑ s ∈ S, |f s|) / (S.card : ℝ)) ^ 2 ≤
    (∑ s ∈ S, f s ^ 2) / (S.card : ℝ)
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hS)).2
  convert h using 1
  field_simp

private theorem sampleMean_centered_square (hk : k ≤ n) (f : Finset (Fin n) → ℝ)
    (μ : ℝ) (hμ : sampleMean k f = μ) :
    sampleMean k (fun s => (f s - μ)^2) = sampleMean k (fun s => (f s)^2) - μ^2 := by
  simp_rw [show ∀ x : ℝ, (x - μ)^2 = x^2 - (2 * μ) * x + μ^2 from fun x => by ring]
  rw [sampleMean_add, sampleMean_sub, sampleMean_mul, hμ, sampleMean_const hk]
  ring

/-- The overlap variance is at most `n` for two uniform size-`k` samples. -/
private theorem overlap_variance_le (B : Finset (Fin n)) (hB : B.card = k) (hk : k ≤ n) :
    sampleMean k (fun s => (((s ∩ B).card : ℝ) - (k : ℝ)^2 / n)^2) ≤ n := by
  have hMean : sampleMean k (fun s => ((s ∩ B).card : ℝ)) = (k : ℝ)^2 / n := by
    rw [overlap_mean B hk, hB, pow_two]
  rw [sampleMean_centered_square hk _ _ hMean, overlap_second_moment B hk, hB]
  have hMoment := DesaiCriticalPoissonKernel.overlapBinomialMoment_le hk 2
  simp only [DesaiCriticalPoissonKernel.overlapBinomialMoment] at hMoment
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.mul_one, Nat.cast_ofNat] at hMoment
  have hμ : (k : ℝ) ^ 2 / n ≤ n := by
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      apply (div_le_iff₀ hn').2
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
      simpa only [pow_two] using mul_le_mul hk' hk' (by positivity) (by positivity)
  linarith only [hMoment, hμ, show (k : ℝ) * k / n = (k : ℝ)^2 / n by ring]

private theorem reference_le (hk : k ≤ n) : k * k / n ≤ k :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right k hk)

private theorem mean_sub_reference (hn : 0 < n) :
    0 ≤ (k : ℝ)^2 / n - (↑(k * k / n) : ℝ) ∧
      (k : ℝ)^2 / n - (↑(k * k / n) : ℝ) ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : ((k * k % n : ℕ) : ℝ) + (n : ℝ) * (↑(k * k / n) : ℝ) = (k : ℝ)^2 := by
    have h := Nat.mod_add_div (k * k) n
    simpa only [Nat.cast_add, Nat.cast_mul, pow_two] using
      (congrArg (Nat.cast : ℕ → ℝ) h)
  have hrem : (↑(k * k % n) : ℝ) < n := by exact_mod_cast Nat.mod_lt (k * k) hn
  have hdiv : (k : ℝ)^2 / n - (↑(k * k / n) : ℝ) = (↑(k * k % n) : ℝ) / n := by
    apply (eq_div_iff hn'.ne').2
    field_simp
    linarith only [heq]
  rw [hdiv]
  exact ⟨by positivity, (div_le_one hn').2 hrem.le⟩

private theorem reference_ge (hn : 16 ≤ n) (hh : n ≤ 2 * k) :
    (n : ℝ) / 8 ≤ (↑(k * k / n) : ℝ) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hh' : (n : ℝ) ≤ 2 * k := by exact_mod_cast hh
  have hμ : (n : ℝ) / 4 ≤ (k : ℝ)^2 / n := by
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < n)).2
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hh' 2
    nlinarith only [h]
  linarith only [hn', hμ, (mean_sub_reference (k := k) (by omega : 0 < n)).2]

private theorem reference_distance_le (hn : 0 < n) (hk : k ≤ n) :
    ((k : ℝ) - (↑(k * k / n) : ℝ)) ≤ (↑(n - k) : ℝ) + 1 := by
  have hsub : (k : ℝ) - (k : ℝ)^2 / n ≤ (↑(n - k) : ℝ) := by
    rw [Nat.cast_sub hk]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 2 * (k : ℝ) - n ≤ (k : ℝ)^2 / n := by
      apply (le_div_iff₀ hn').2
      nlinarith only [sq_nonneg ((n : ℝ) - k)]
    linarith only [h]
  linarith only [hsub, (mean_sub_reference (k := k) hn).2]

private theorem sampleMean_reference_distance_le (B : Finset (Fin n)) (hB : B.card = k)
    (hn : 0 < n) (hk : k ≤ n) :
    sampleMean k (fun s => |((s ∩ B).card : ℝ) - (↑(k * k / n) : ℝ)|) ≤
      Real.sqrt n + 1 := by
  let μ := (k : ℝ)^2 / n
  have hCauchy := sampleMean_abs_sq_le hk (fun s => ((s ∩ B).card : ℝ) - μ)
  have hAbs : sampleMean k (fun s => |((s ∩ B).card : ℝ) - μ|) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hCauchy.trans (overlap_variance_le B hB hk))
  have hFloor := mean_sub_reference (k := k) hn
  calc
    _ ≤ sampleMean k (fun s => |((s ∩ B).card : ℝ) - μ| + 1) := by
      apply sampleMean_mono
      intro s _
      exact (abs_sub_le _ μ _).trans
        (add_le_add_right ((abs_of_nonneg hFloor.1).trans_le hFloor.2) _)
    _ ≤ _ := by rw [sampleMean_add, sampleMean_const hk]; linarith only [hAbs]

/-- The reference overlap is `floor(k²/n)`. The expectation uses the truncated weight. -/
private theorem weight_freezing_bound (B : Finset (Fin n)) (hB : B.card = k)
    (hn : 16 ≤ n) (hk : k ≤ n) (hh : n ≤ 2 * k) :
    sampleMean k (fun s => |weight k (s ∩ B).card - weight k (k * k / n)|) ≤
      (7232 : ℝ) * ((Real.sqrt n + 1) / n) + (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8) := by
  let m₀ := k * k / n
  let err (s : Finset (Fin n)) := |weight k (s ∩ B).card - weight k m₀|
  let low (s : Finset (Fin n)) := if ((s ∩ B).card : ℝ) < (n : ℝ) / 8 then err s else 0
  let dist (s : Finset (Fin n)) := |((s ∩ B).card : ℝ) - (m₀ : ℝ)|
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ := reference_ge hn hh
  have hk₂ : 2 ≤ k := by omega
  have hUpper : sampleMean k err ≤ sampleMean k (fun s => (7232 / (n : ℝ)) * dist s + low s) := by
    apply sampleMean_mono
    intro s hs
    by_cases hlow : ((s ∩ B).card : ℝ) < (n : ℝ) / 8
    · have hp : 0 ≤ (7232 / (n : ℝ)) * dist s := by dsimp [dist]; positivity
      simpa only [low, ite_eq_left hlow] using le_add_of_nonneg_left hp
    · have hm : 2 ≤ (s ∩ B).card := by
        exact_mod_cast (show (2 : ℝ) ≤ ((s ∩ B).card : ℝ) by linarith [le_of_not_gt hlow])
      have hm₀₂ : 2 ≤ m₀ := by
        exact_mod_cast (show (2 : ℝ) ≤ (m₀ : ℝ) by linarith)
      have hmk : (s ∩ B).card ≤ k :=
        (card_le_card inter_subset_left).trans_eq (mem_samples.mp hs)
      have h := DesaiQ174Probe.weight_change (k := (k : ℝ)) hn' (by exact_mod_cast hk₂)
        (by exact_mod_cast hk) (le_of_not_gt hlow) hm₀
        (by exact_mod_cast hmk) (by exact_mod_cast reference_le hk)
      simp only [err, dist, low, ite_eq_right hlow, add_zero,
        DesaiSmallOverlapTail.weight, ite_eq_left hm, ite_eq_left hm₀₂]
      convert h using 1
      ring
  have hLow : sampleMean k low ≤ (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8) :=
    (DesaiSmallOverlapTail.low_overlap_weight_error_le B hk m₀ (reference_le hk)).trans
      (mul_le_mul_of_nonneg_left (DesaiSmallOverlapTail.low_overlap_tail_uniform B hB hk hh)
        (by positivity))
  calc
    _ ≤ sampleMean k (fun s => (7232 / (n : ℝ)) * dist s + low s) := hUpper
    _ ≤ _ := by
      rw [sampleMean_add, sampleMean_mul]
      calc
        _ ≤ (7232 / (n : ℝ)) * (Real.sqrt n + 1) + _ :=
          add_le_add (mul_le_mul_of_nonneg_left
            (sampleMean_reference_distance_le B hB (by omega) hk) (by positivity)) hLow
        _ = _ := by ring

private theorem abs_parity (m : ℕ) : |(-1 : ℝ)^m| = 1 := by simp [abs_pow]

private theorem parityKernel_eq_sampleMean (B : Finset (Fin n)) :
    parityKernel B = sampleMean B.card (overlapSign B) :=
  sampleMean_pairOverlap B (fun m => (-1 : ℝ)^m)

private theorem weightedOverlap_approx (B : Finset (Fin n)) (hB : B.card = k)
    (hn : 16 ≤ n) (hk : k ≤ n) (hh : n ≤ 2 * k) :
    |weightedOverlap n k - weight k (k * k / n) * parityKernel B| ≤
      (7232 : ℝ) * ((Real.sqrt n + 1) / n) + (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8) := by
  rw [weightedOverlap_eq_sampleMean B hB, parityKernel_eq_sampleMean, hB,
    ← sampleMean_mul, ← sampleMean_sub]
  apply (abs_sampleMean_le _).trans
  convert weight_freezing_bound B hB hn hk hh using 1
  congr 1
  funext s
  rw [show overlapSign B s * weight k #(s ∩ B) - weight k (k * k / n) * overlapSign B s =
      overlapSign B s * (weight k #(s ∩ B) - weight k (k * k / n)) by ring,
    abs_mul, overlapSign, abs_parity, one_mul]

private theorem inv_nat_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat

private theorem weight_error_bound_tendsto_zero :
    Tendsto (fun n : ℕ => (7232 : ℝ) * ((Real.sqrt n + 1) / n) +
      (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSqrt := Real.tendsto_sqrt_atTop.comp hN
  have h := (tendsto_inv_atTop_zero.comp hSqrt).add inv_nat_tendsto_zero
  have hLeading : Tendsto (fun n : ℕ => (Real.sqrt n + 1) / n) atTop (𝓝 0) := by
    simp only [zero_add] at h
    apply h.congr
    intro n
    have hSq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    change (Real.sqrt n)⁻¹ + (n : ℝ)⁻¹ = (Real.sqrt n + 1) / n
    rw [add_div]
    congr 1
    · calc
        _ = Real.sqrt n / (Real.sqrt n)^2 := by
          by_cases hz : Real.sqrt (n : ℝ) = 0
          · simp [hz]
          · field_simp
        _ = _ := by rw [hSq]
    · rw [one_div]
  simpa using (hLeading.const_mul 7232).add DesaiSmallOverlapTail.quadratic_envelope_tendsto_zero

private theorem weight_diagonal (hk : 2 ≤ k) :
    weight k k = (k : ℝ) / (k + 2 : ℝ) := by
  simp [DesaiSmallOverlapTail.weight, hk, weightReal]

private theorem reference_weight_difference (hn : 16 ≤ n) (hk : k ≤ n) (hh : n ≤ 2 * k) :
    |weight k (k * k / n) - weight k k| ≤
      (7232 : ℝ) * (((k : ℝ) - (↑(k * k / n) : ℝ)) / n) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hk₂ : 2 ≤ k := by omega
  have hmk : (↑(k * k / n) : ℝ) ≤ (k : ℝ) := by exact_mod_cast reference_le hk
  have hLow := reference_ge hn hh
  have hm₂ : 2 ≤ k * k / n := by
    exact_mod_cast (show (2 : ℝ) ≤ (↑(k * k / n) : ℝ) by linarith)
  have h := DesaiQ174Probe.weight_change (k := (k : ℝ)) hn' (by exact_mod_cast hk₂)
    (by exact_mod_cast hk) hLow (hLow.trans hmk) hmk le_rfl
  simpa only [DesaiSmallOverlapTail.weight, ite_eq_left hk₂, ite_eq_left hm₂,
    abs_of_nonpos (sub_nonpos.mpr hmk), neg_sub] using h

private theorem reference_weight_bounded (hn : 16 ≤ n) (hk : k ≤ n) (hh : n ≤ 2 * k) :
    |weight k (k * k / n)| ≤ 7233 := by
  have hDiff := reference_weight_difference hn hk hh
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hRatio : ((k : ℝ) - (↑(k * k / n) : ℝ)) / n ≤ 1 :=
    (div_le_one hn').2 ((sub_le_self _ (by positivity)).trans hk')
  have hDiag : |weight k k| ≤ 1 := by
    rw [weight_diagonal (by omega), abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith)
  have h := (abs_sub_le (weight k (k * k / n)) (weight k k) 0)
  simp only [sub_zero] at h
  linarith only [h, hDiff, hRatio, hDiag]

private theorem reference_weight_tendsto_one {K : ℕ → ℕ}
    (hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n)
    (hRatio : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => weight (K n) (K n * K n / n)) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := inv_nat_tendsto_zero
  have hBound : Tendsto (fun n => (7232 : ℝ) * (((n - K n : ℕ) : ℝ) / n + (n : ℝ)⁻¹) +
      (4 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((hRatio.add hInv).const_mul 7232).add (hInv.const_mul 4)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hBound
  filter_upwards [hRange, eventually_ge_atTop (16 : ℕ)] with n hn h16
  obtain ⟨hk₂, hk, hh⟩ := hn
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hHalf : (n : ℝ) ≤ 2 * K n := by exact_mod_cast hh
  have hDiff := reference_weight_difference h16 hk hh
  have hDist := div_le_div_of_nonneg_right
    (reference_distance_le (k := K n) (by omega) hk) hN.le
  rw [add_div, one_div] at hDist
  have hDiag : |weight (K n) (K n) - 1| ≤ (4 : ℝ) * (n : ℝ)⁻¹ := by
    rw [weight_diagonal hk₂,
      show (K n : ℝ) / (K n + 2 : ℝ) - 1 = -2 / (K n + 2 : ℝ) by
        have h : (0 : ℝ) < (K n : ℝ) + 2 := by positivity
        field_simp; ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K n + 2 : ℝ)),
      abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) hN]
    linarith only [hHalf]
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (weight (K n) (K n)) 1).trans
    (add_le_add (hDiff.trans (mul_le_mul_of_nonneg_left hDist (by norm_num))) hDiag)

private def initialSegment (h : c ≤ n) : Finset (Fin n) :=
  univ.map (Fin.castLEEmb h)

@[simp] private theorem initialSegment_card (h : c ≤ n) : (initialSegment h).card = c := by
  simp [initialSegment]

private def complementSupport (K : ℕ → ℕ) (n : ℕ) : Finset (Fin n) :=
  initialSegment (Nat.sub_le n (K n))

private theorem complementSupport_card (K : ℕ → ℕ) (n : ℕ) :
    (complementSupport K n).card = n - K n := initialSegment_card _

private theorem support_card (K : ℕ → ℕ) (hk : K n ≤ n) :
    ((complementSupport K n)ᶜ).card = K n := by
  rw [card_compl, complementSupport_card, Fintype.card_fin]
  omega

private theorem complement_fraction_tendsto_zero {K : ℕ → ℕ} {lam : ℝ}
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop (𝓝 lam)) :
    Tendsto (fun n => ((n - K n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have h := (hScale.mul inv_nat_tendsto_zero)
  simp only [mul_zero] at h
  have hs := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp h
  simp only [Real.sqrt_zero] at hs
  apply hs.congr
  intro n
  change √((((n - K n : ℕ) : ℝ)^2 / n) * (n : ℝ)⁻¹) = _
  rw [show ((↑(n - K n) : ℝ)^2 / n) * (n : ℝ)⁻¹ =
      ((↑(n - K n) : ℝ) / n)^2 by rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

private theorem signed_kernel_tendsto {K : ℕ → ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop (𝓝 lam)) :
    Tendsto (fun n => (-1 : ℝ)^n * parityKernel (complementSupport K n)ᶜ) atTop
      (𝓝 (Real.exp (-2 * lam))) := by
  have h := DesaiCriticalPoissonKernel.tendsto_overlapParitySeries
    (fun n => Nat.sub_le n (K n)) hlam hScale
  apply h.congr
  intro n
  let B := complementSupport K n
  have hB := complementSupport_card K n
  change (∑' r, (-2 : ℝ)^r * DesaiCriticalPoissonKernel.overlapBinomialMoment n (n - K n) r) =
    (-1 : ℝ)^n * parityKernel Bᶜ
  rw [← DesaiCriticalPoissonKernel.sampleMean_overlapSign_eq_tsum B hB (Nat.sub_le _ _),
    parityKernel_compl, Fintype.card_fin, ← mul_assoc, ← mul_pow]
  norm_num
  rw [show B.card = n - K n from hB]

private theorem weight_approximation_tendsto {K : ℕ → ℕ}
    (hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n) (signed : ℕ → ℝ)
    (hSign : ∀ n, |signed n| = 1) :
    Tendsto (fun n => signed n * (weightedOverlap n (K n) -
      weight (K n) (K n * K n / n) * parityKernel (complementSupport K n)ᶜ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ weight_error_bound_tendsto_zero
  filter_upwards [hRange, eventually_ge_atTop (16 : ℕ)] with n hn h16
  rw [Real.norm_eq_abs, abs_mul, hSign, one_mul]
  exact weightedOverlap_approx _ (support_card K hn.2.1) h16 hn.2.1 hn.2.2

/-- The signed, scaled critical limit for eventually admissible support sizes. -/
theorem critical_limit (K : ℕ → ℕ)
    (hSupport : ∀ᶠ n in atTop, K n ≤ n)
    {lam : ℝ}
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => (-1 : ℝ)^n * ((n : ℝ) * ((n : ℝ) - 1) * oscillation n (K n)))
      atTop (𝓝 (Real.exp (-2 * lam))) := by
  have hlam : 0 ≤ lam := ge_of_tendsto hScale (Eventually.of_forall fun _ => by positivity)
  have hFraction := complement_fraction_tendsto_zero hScale
  have hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n := by
    filter_upwards [hSupport, hFraction (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (4 : ℕ)] with n hk hHalf hn
    have hnReal : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hHalfNat : 2 * (n - K n) < n := by
      exact_mod_cast (show 2 * ((n - K n : ℕ) : ℝ) < n by
        linarith only [(div_lt_iff₀ hnReal).mp hHalf])
    omega
  have hError := weight_approximation_tendsto hRange (fun n => (-1 : ℝ)^n) abs_parity
  have hWeight := reference_weight_tendsto_one hRange hFraction
  have hMain := (signed_kernel_tendsto hlam hScale).mul hWeight
  have h := hMain.add hError
  simp only [mul_one, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [scaled_oscillation_eq_weightedOverlap hn]
  ring

/-- Order the elements of a size-`c` support and assign distinct partners in its complement. -/
private def supportPairing (B : Finset (Fin n)) (hB : B.card = c)
    (hc : 2 * c ≤ n) : Pairing B c := by
  let left := (B.equivFinOfCardEq hB).symm
  let right := Bᶜ.equivFinOfCardEq (show Bᶜ.card = n - c by rw [card_compl, Fintype.card_fin, hB])
  have hFit : c ≤ n - c := by omega
  exact {
    left := left.toEmbedding.trans (Function.Embedding.subtype _)
    right := (Fin.castLEEmb hFit).trans (right.symm.toEmbedding.trans (Function.Embedding.subtype _))
    left_mem := fun i => (left i).property
    right_notMem := fun i => Finset.mem_compl.mp (right.symm (Fin.castLEEmb hFit i)).property
  }

/-- For the actual split count, the mass of zero splits is bounded by its normalized variance. -/
private theorem residual_mass_le_variance {B : Finset (Fin n)} (P : Pairing B c)
    (μ : ℝ) (hμ : 0 < μ) :
    (P.residualSamples.card : ℝ) / (n.choose c : ℝ) ≤
      sampleMean c (fun s => (((P.splits s).card : ℝ) - μ)^2) / μ^2 := by
  have hMono : sampleMean c (fun s => if ¬ (P.splits s).Nonempty then μ^2 else 0) ≤
      sampleMean c (fun s => (((P.splits s).card : ℝ) - μ)^2) := by
    apply sampleMean_mono
    intro s _
    split
    · rename_i hs
      have hEmpty : P.splits s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [hEmpty]
    · positivity
  apply (le_div_iff₀ (sq_pos_of_pos hμ)).2
  have hEq : sampleMean c (fun s => if ¬ (P.splits s).Nonempty then μ^2 else 0) =
      ((P.residualSamples.card : ℝ) / (n.choose c : ℝ)) * μ^2 := by
    rw [sampleMean, ← Finset.sum_filter, sum_const, nsmul_eq_mul, card_samples, Fintype.card_fin]
    change (P.residualSamples.card : ℝ) * μ^2 / (n.choose c : ℝ) = _
    ring
  rwa [← hEq]

/-- The parity involution and the split-count second moment control Desai's kernel. -/
private theorem abs_parityKernel_le (B : Finset (Fin n)) (hB : B.card = c)
    (hc : 2 ≤ c) (hh : 2 * c ≤ n) :
    |parityKernel Bᶜ| ≤ (n : ℝ) / (c : ℝ)^2 + 32 / n := by
  let P := supportPairing B hB hh
  let p := splitProbability n c
  let q := twoSplitProbability n c
  let μ := (c : ℝ) * p
  have hcn : c ≤ n := by omega
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hh' : 2 * (c : ℝ) ≤ n := by exact_mod_cast hh
  have hCov : q - p^2 ≤ 32 / (n : ℝ) * p^2 :=
    DesaiQ174Probe.split_covariance_bound hn' hc' hh'
  have hN : (0 : ℝ) < n := by linarith
  have hN₁ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hC : (0 : ℝ) < c := by linarith
  have hProd : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hN hN₁
  have hP : (c : ℝ) / n ≤ p := by
    dsimp [p, splitProbability]
    rw [div_le_div_iff₀ hN hProd]
    have he : 0 ≤ (c : ℝ) * n * ((n : ℝ) + 1 - 2 * c) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith only [he]
  have hLower : (c : ℝ)^2 / n ≤ μ := by
    rw [pow_two, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hP hC.le
  have hμ : 0 < μ := (div_pos (sq_pos_of_pos hC) hN).trans_le hLower
  have hMean : sampleMean c (fun s => ((P.splits s).card : ℝ)) = μ :=
    DesaiOverlapMoments.split_count_mean P hcn (by omega) (by omega)
  have hVar : sampleMean c (fun s => (((P.splits s).card : ℝ) - μ)^2) ≤
      μ + 32 / (n : ℝ) * μ^2 := by
    rw [sampleMean_centered_square hcn _ _ hMean,
      DesaiOverlapMoments.split_count_second_moment P hcn hc (by omega),
      Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
    change μ + (c : ℝ) * ((c : ℝ) - 1) * q - μ^2 ≤ μ + 32 / (n : ℝ) * μ^2
    have h := mul_le_mul_of_nonneg_left hCov
      (show 0 ≤ (c : ℝ) * ((c : ℝ) - 1) from mul_nonneg hC.le (by linarith))
    have hDiscard : 0 ≤ (c : ℝ) * (1 + 32 / (n : ℝ)) * p^2 := by positivity
    dsimp [μ]
    nlinarith only [h, hDiscard]
  calc
    |parityKernel Bᶜ| ≤ (P.residualSamples.card : ℝ) / (n.choose c : ℝ) := by
      simpa only [Fintype.card_fin] using P.abs_parityKernel_le_residualMass hB
    _ ≤ _ := (residual_mass_le_variance P μ hμ).trans
      ((div_le_div_of_nonneg_right hVar (sq_nonneg μ)).trans (by
        rw [add_div, mul_div_cancel_right₀ _ (sq_pos_of_pos hμ).ne']
        apply add_le_add_left
        have hRecip := one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hC) hN) hLower
        rw [one_div_div] at hRecip
        convert hRecip using 1
        rw [pow_two]
        field_simp))

private theorem supercritical_weighted_kernel_tendsto {K : ℕ → ℕ}
    (hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n)
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop atTop) :
    Tendsto (fun n => weight (K n) (K n * K n / n) *
        parityKernel (complementSupport K n)ᶜ) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ) / ((n - K n : ℕ) : ℝ)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hScale
  have hBound : Tendsto (fun n : ℕ => (7233 : ℝ) *
      ((n : ℝ) / ((n - K n : ℕ) : ℝ)^2 + 32 / (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hInv.add (inv_nat_tendsto_zero.const_mul 32)).const_mul 7233
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hBound
  filter_upwards [hRange, hScale.eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (16 : ℕ)]
    with n hn h2 h16
  have hc : 2 ≤ n - K n := by
    by_contra! h
    have hc' : ((n - K n : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (show n - K n ≤ 1 by omega)
    have hn' : (16 : ℝ) ≤ n := by exact_mod_cast h16
    have hSq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (n - K n)) hc' 2
    have hScale' := (le_div_iff₀ (show (0 : ℝ) < n by linarith)).1 h2
    have hSq' : ((n - K n : ℕ) : ℝ)^2 ≤ 1 := by simpa only [one_pow] using hSq
    linarith only [hn', hSq', hScale']
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (reference_weight_bounded h16 hn.2.1 hn.2.2)
    (abs_parityKernel_le _ (complementSupport_card K n) hc (by omega))
    (abs_nonneg _) (by norm_num)

/-- The scaled supercritical limit, including the midpoint `n = 2k`. -/
theorem supercritical_limit (K : ℕ → ℕ)
    (hMidpoint : ∀ᶠ n in atTop, n ≤ 2 * K n)
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * oscillation n (K n)) atTop (𝓝 0) := by
  have hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n := by
    filter_upwards [hMidpoint, hScale.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (4 : ℕ)] with n hMid hScaleOne hn
    have hk : K n < n := by
      by_contra! h
      norm_num [Nat.sub_eq_zero_of_le h] at hScaleOne
    omega
  have hError := weight_approximation_tendsto hRange (fun _ => 1) (fun _ => abs_one)
  have h := (supercritical_weighted_kernel_tendsto hRange hScale).add hError
  simp only [one_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [scaled_oscillation_eq_weightedOverlap hn]
  ring

end

end DesaiOscillationThreshold

end
