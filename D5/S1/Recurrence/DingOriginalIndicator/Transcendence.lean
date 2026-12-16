/- GID: D5/S1/Recurrence/DingOriginalIndicator/Transcendence
   generality: G
   mirror-B: D5/B/S1/Recurrence/DingOriginalIndicator/Transcendence
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.LaurentSeries]
   utility: none
   digest: Ding’s original indicator series is transcendental over the rational function field for every modulus at least two. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original indicator recurrence in Ding, arXiv:2612.17056v2, (10.1).
Dyadic coefficient mass gives radial growth, which excludes polynomial relations
by comparing the growth rates of their finitely many nonzero terms. -/

open Finset Filter
open scoped Topology LaurentSeries RatFunc

namespace D5.S1.Recurrence.DingOriginalIndicator

section Recurrence

/-- The original indicator coefficients in Ding (10.1). -/
def a (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 =>
    let u := a m ((n+2)/2)
    if (n+2) % 2 = 0 then u
    else u + a m ((n+2)/2 + if m ∣ u then 0 else 1)
termination_by n => n
decreasing_by
  all_goals first | omega | (split <;> omega)

@[simp] private theorem a_zero (m : ℕ) : a m 0 = 0 := a.eq_1 m
@[simp] private theorem a_one (m : ℕ) : a m 1 = 1 := a.eq_2 m

private theorem even (m n : ℕ) : a m (2*n) = a m n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+2 by omega, a.eq_3]
    rw [ite_eq_left (by omega), show (2*n+2)/2 = n+1 by omega]

private theorem odd (m n : ℕ) (hn : 0 < n) :
    a m (2*n+1) = a m n + a m (n + if m ∣ a m n then 0 else 1) := by
  rw [show 2*n+1 = (2*n-1)+2 by omega, a.eq_3]
  rw [ite_eq_right (by omega), show (2*n-1+2)/2 = n by omega]

/-- The two initial values and the positive-parent equations in Ding (10.1). -/
def OriginalRecurrence (m : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ n : ℕ, 0 < n →
    f (2*n) = f n ∧ f (2*n+1) = f n + f (n + if m ∣ f n then 0 else 1)

/-- The coefficients bundled with their source recurrence. -/
def sourceSolution (m : ℕ) : { f : ℕ → ℕ // OriginalRecurrence m f } :=
  ⟨a m, a_zero m, a_one m, fun n hn => ⟨even m n, odd m n hn⟩⟩

private theorem eq_a_of_original (m : ℕ) (f : ℕ → ℕ) (hf : OriginalRecurrence m f) :
    f = a m := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hbase : n ≤ 1
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · simpa using hf.1
      · simpa using hf.2.1
    have hpos : 0 < n/2 := by omega
    have hz := hf.2.2 (n/2) hpos
    have ha := (sourceSolution m).property.2.2 (n/2) hpos
    change a m (2*(n/2)) = a m (n/2) ∧
      a m (2*(n/2)+1) = a m (n/2) +
        a m (n/2 + if m ∣ a m (n/2) then 0 else 1) at ha
    have heq := ih (n/2) (by omega)
    by_cases hEven : n % 2 = 0
    · have he : 2 * (n/2) = n := by omega
      rw [← he, hz.1, ha.1, heq]
    · have ho : 2 * (n/2) + 1 = n := by omega
      rw [← ho, hz.2, ha.2, heq]
      rw [ih _ (by split <;> omega)]

private theorem prefix_values (m k : ℕ) (hm : 2 ≤ m) :
    a m (2^k) = 1 ∧ a m (2^k+1) = k+1 := by
  have hm' : ¬ m ∣ 1 := by
    simp only [Nat.dvd_one]
    omega
  induction k with
  | zero =>
    change a m 1 = 1 ∧ a m (2*1) = 1
    rw [even, a_one]
    simp
  | succ k ih =>
    have hpos : 0 < 2^k := Nat.two_pow_pos k
    rw [pow_succ', even, odd _ _ hpos, ih.1, ite_eq_right hm', ih.2]
    omega

private theorem freeze_index (m : ℕ) (hm : 2 ≤ m) :
    a m (2^(m-1)+1) = m ∧ 2^(m-1) ≤ 2^(m-1)+1 ∧
      2^(m-1)+1 < 2^((m-1)+1) := by
  have h : 2 ≤ (2 : ℕ)^(m-1) := by
    calc
      2 = 2^1 := by decide
      _ ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ', (prefix_values m (m-1) hm).2]
  omega

private def mass (m n : ℕ) : ℕ :=
  if m ∣ a m n then a m n else a m n + a m (n+1)

private theorem local_mass (m n : ℕ) (hn : 0 < n) :
    mass m (2*n) + mass m (2*n+1) ≤ 3 * mass m n := by
  have he : a m (2*n+1+1) = a m (n+1) := by
    rw [show 2*n+1+1 = 2*(n+1) by omega, even]
  by_cases hd : m ∣ a m n
  · have ha : a m (2*n+1) = a m n + a m n := by rw [odd _ _ hn, ite_eq_left hd, add_zero]
    have hchild : m ∣ a m n + a m n := Nat.dvd_add hd hd
    simp [mass, even, ha, hd, hchild]
    omega
  · have ha : a m (2*n+1) = a m n + a m (n+1) := by rw [odd _ _ hn, ite_eq_right hd]
    simp only [mass, even, ha, he, ite_eq_right hd]
    split <;> omega

private theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d : ℕ) :
    (∑ j ∈ range (2*d), f j) = ∑ j ∈ range d, (f (2*j) + f (2*j+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1) = 2*d+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih]
    ac_rfl

private def block {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q d : ℕ) : M :=
  ∑ j ∈ range (2^d), f (2^d*q+j)

private theorem block_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q d : ℕ) :
    block f q (d+1) = block (fun n => f (2*n) + f (2*n+1)) q d := by
  simp only [block, pow_succ']
  rw [sum_pairs]
  apply sum_congr rfl
  intro j _
  congr 1 <;> congr 1 <;> ring

private theorem index_bound (m n : ℕ) : a m n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    by_cases he : n % 2 = 0
    · have h : n = 2*(n/2) := by omega
      calc
        a m n = a m (n/2) := by rw [← even m (n/2), ← h]
        _ ≤ n/2 := ih _ (by omega)
        _ ≤ n := by omega
    · have h : n = 2*(n/2)+1 := by omega
      have ho := odd m (n/2) (by omega)
      rw [← h] at ho
      rw [ho]
      have hl := ih (n/2) (by omega)
      split
      · simp only [add_zero]
        omega
      · have hr := ih (n/2+1) (by omega)
        omega

private theorem block_halves {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q d : ℕ) :
    block f q (d+1) = block f (2*q) d + block f (2*q+1) d := by
  simp only [block, pow_succ, mul_two (2^d)]
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro j _
    congr 1
    ring
  · apply sum_congr rfl
    intro j _
    congr 1
    ring

private theorem frozen_block (m q d : ℕ) (hq : 0 < q) (hd : m ∣ a m q) :
    block (a m) q d = 3^d * a m q := by
  induction d generalizing q with
  | zero => simp [block]
  | succ d ih =>
    have ha : a m (2*q+1) = a m q + a m q := by
      rw [odd _ _ hq, ite_eq_left hd, add_zero]
    rw [block_halves, ih _ (by omega) (by rwa [even]),
      ih _ (by omega) (by rw [ha]; exact Nat.dvd_add hd hd), even, ha, pow_succ]
    ring

private theorem block_mass (m d : ℕ) (hm : 2 ≤ m) :
    block (mass m) 1 d ≤ 2 * 3^d := by
  induction d with
  | zero =>
    have hm' : ¬ m ∣ 1 := by simp only [Nat.dvd_one]; omega
    have h2 : a m 2 = 1 := even m 1 |>.trans (a_one m)
    simp [block, mass, hm', h2]
  | succ d ih =>
    rw [block_succ, pow_succ]
    calc
      _ ≤ block (fun n => 3 * mass m n) 1 d := by
        apply sum_le_sum
        intro j _
        apply local_mass
        have := Nat.two_pow_pos d
        simp
      _ = 3 * block (mass m) 1 d := by simp [block, mul_sum]
      _ ≤ 2 * (3^d * 3) := by omega

private theorem block_eq_Ico {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q d : ℕ) :
    block f q d = ∑ j ∈ Ico (2^d*q) (2^d*q+2^d), f j := by
  simp [block, sum_Ico_eq_sum_range]

private theorem dyadic_upper (m k : ℕ) (hm : 2 ≤ m) :
    block (a m) 1 k ≤ 2 * 3^k := by
  apply le_trans _ (block_mass m k hm)
  apply sum_le_sum
  intro j _
  unfold mass
  split <;> omega

private theorem dyadic_bounds (m k : ℕ) (hm : 2 ≤ m) (hk : m-1 ≤ k) :
    m * 3^(k-(m-1)) ≤ ∑ n ∈ Ico (2^k) (2^(k+1)), a m n ∧
      (∑ n ∈ Ico (2^k) (2^(k+1)), a m n) ≤ 2 * 3^k := by
  have hblock : block (a m) 1 k = ∑ n ∈ Ico (2^k) (2^(k+1)), a m n := by
    rw [block_eq_Ico, mul_one, pow_succ, mul_two]
  rw [← hblock]
  constructor
  · let q := 2^(m-1)+1
    let d := k-(m-1)
    obtain ⟨hv, hlo, hhi⟩ := freeze_index m hm
    have hq : 0 < q := by dsimp [q]; omega
    have hd : m ∣ a m q := by change m ∣ a m (2^(m-1)+1); rw [hv]
    have ht : 2^d * 2^(m-1) = (2 : ℕ)^k := by
      rw [← pow_add]
      congr 1
      dsimp [d]
      omega
    have hsub :
        Ico (2^d*q) (2^d*q+2^d) ⊆ Ico (2^k*1) (2^k*1+2^k) := by
      intro j hj
      simp only [mem_Ico, mul_one] at hj ⊢
      refine ⟨ht ▸ ?_, ?_⟩
      · exact (Nat.mul_le_mul_left (2^d) hlo).trans hj.1
      · have hc : q+1 ≤ 2^((m-1)+1) := by dsimp [q]; omega
        have hl := Nat.mul_le_mul_left (2^d) hc
        rw [mul_add, mul_one, pow_succ, ← mul_assoc, ht, mul_two] at hl
        exact hj.2.trans_le hl
    have hle : block (a m) q d ≤ block (a m) 1 k := by
      rw [block_eq_Ico, block_eq_Ico]
      exact sum_le_sum_of_subset hsub
    have hval : a m q = m := hv
    rw [frozen_block m q d hq hd, hval, mul_comm] at hle
    exact hle
  · exact dyadic_upper m k hm

end Recurrence

section RadialGrowth

private noncomputable def radius (k : ℕ) : ℝ := Real.exp (-(2 / 2^k))

private theorem radius_pos (k : ℕ) : 0 < radius k := Real.exp_pos _
private theorem radius_lt_one (k : ℕ) : radius k < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))

private theorem gap_bounds (k : ℕ) :
    (2 * Real.exp (-2)) * ((1 : ℝ)/2)^k ≤ 1 - radius k ∧
      1 - radius k ≤ 2 * ((1 : ℝ)/2)^k := by
  let t : ℝ := 2 / 2^k
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t ≤ 2 := by
    dsimp [t]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have heq : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hl : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have hle := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [heq, mul_add, mul_one] at hle
  change 2 * Real.exp (-2) * (1 / 2)^k ≤ 1 - Real.exp (-t) ∧
    1 - Real.exp (-t) ≤ 2 * (1/2)^k
  have htp : t = 2 * ((1 : ℝ)/2)^k := by simp [t, div_eq_mul_inv]
  have hlow := mul_le_mul_of_nonneg_right hl ht
  constructor
  · calc
      _ = Real.exp (-2) * t := by rw [htp]; ring
      _ ≤ Real.exp (-t) * t := hlow
      _ ≤ 1 - Real.exp (-t) := by linarith
  · linarith [Real.one_sub_le_exp_neg t, htp]

private theorem radius_tendsto : Tendsto radius atTop (𝓝 1) := by
  have hpow : Tendsto (fun k : ℕ => ((1 : ℝ)/2)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have harg : Tendsto (fun k : ℕ => -(2 / (2 : ℝ)^k)) atTop (𝓝 0) := by
    simpa [div_pow, div_eq_mul_inv] using (hpow.const_mul (2 : ℝ)).neg
  have he : Tendsto Real.exp (𝓝 0) (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt
  rw [Real.exp_zero] at he
  exact he.comp harg

private noncomputable def weight (m k n : ℕ) : ℝ := (a m n : ℝ) * radius k ^ n

private theorem weight_nonneg (m k n : ℕ) : 0 ≤ weight m k n := by
  unfold weight
  have := radius_pos k
  positivity

private theorem weight_summable (m k : ℕ) : Summable (weight m k) := by
  have hpos := radius_pos k
  have hn : ‖radius k‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hpos] using radius_lt_one k
  refine (summable_pow_mul_geometric_of_norm_lt_one 1 hn).of_nonneg_of_le (weight_nonneg m k) ?_
  intro n
  simp only [weight, pow_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast index_bound m n) (by positivity)

private theorem weight_upper (k h n : ℕ) (hn : 2^(k+h) ≤ n) :
    radius k ^ n ≤ ((1 : ℝ)/4)^(h+1) := by
  have hge : h+1 ≤ (2 : ℕ)^h := Nat.lt_two_pow_self
  have hmul : (2 : ℝ)^k * (h+1) ≤ n := by
    have hn' : (2 : ℝ)^(k+h) ≤ n := by exact_mod_cast hn
    rw [pow_add] at hn'
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hge) (by positivity)).trans hn'
  have hp : 0 < (2 : ℝ)^k := by positivity
  have harg : (n : ℝ) * (-(2 / 2^k)) ≤ (h+1 : ℝ) * (-2) := by
    have h := (le_div_iff₀ hp).2 (by simpa [mul_comm] using hmul)
    rw [show (n : ℝ) * (-(2 / 2^k)) = -(2 * (n / 2^k)) by ring]
    linarith
  have hquarter : Real.exp (-2) ≤ 1/4 := by
    have hex : Real.exp (-2) = (Real.exp (-1))^2 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [hex]
    calc
      _ ≤ ((1 : ℝ)/2)^2 := by gcongr; exact Real.exp_neg_one_lt_half.le
      _ = 1/4 := by norm_num
  unfold radius
  rw [← Real.exp_nat_mul]
  calc
    _ ≤ Real.exp (((h+1 : ℕ) : ℝ)*(-2)) := Real.exp_le_exp.mpr (by simpa using harg)
    _ = Real.exp (-2)^(h+1) := Real.exp_nat_mul _ _
    _ ≤ (1/4)^(h+1) := by gcongr

private theorem weight_lower (k n : ℕ) (hn : n < 2^(k+1)) : Real.exp (-4) ≤ radius k ^ n := by
  unfold radius
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn' : (n : ℝ) ≤ 2^(k+1) := by exact_mod_cast hn.le
  rw [pow_succ] at hn'
  have hp : 0 < (2 : ℝ)^k := by positivity
  have h : (n : ℝ) / 2^k ≤ 2 := (div_le_iff₀ hp).2 (by simpa [mul_comm] using hn')
  rw [show (n : ℝ) * (-(2 / 2^k)) = -(2 * (n / 2^k)) by ring]
  linarith

private theorem prefix_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (j : ℕ) :
    (∑ n ∈ range (2^(j+1)), f n) = (∑ n ∈ range (2^j), f n) + block f 1 j := by
  simp [block, pow_succ, mul_two, sum_range_add]

private theorem unweighted_prefix (m k : ℕ) (hm : 2 ≤ m) :
    (∑ n ∈ range (2^k), a m n) ≤ 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefix_split, pow_succ]
    have h := dyadic_upper m k hm
    omega

private theorem weighted_block_upper (m k h : ℕ) (hm : 2 ≤ m) :
    block (weight m k) 1 (k+h) ≤ (3 : ℝ)^k / 2 * (3/4)^h := by
  have hb : ∀ n, 2^(k+h) ≤ n → weight m k n ≤ (a m n : ℝ) * (1/4)^(h+1) := by
    intro n hn
    exact mul_le_mul_of_nonneg_left (weight_upper k h n hn) (by positivity)
  calc
    _ ≤ block (fun n => (a m n : ℝ) * (1/4)^(h+1)) 1 (k+h) := by
      apply sum_le_sum
      intro j _
      apply hb
      simp
    _ = ((block (a m) 1 (k+h) : ℕ) : ℝ) * (1/4)^(h+1) := by simp [block, sum_mul]
    _ ≤ (2 * (3 : ℝ)^(k+h)) * (1/4)^(h+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast dyadic_upper m (k+h) hm) (by positivity)
    _ = _ := by
      simp only [pow_add, pow_succ, div_eq_mul_inv, mul_pow, one_mul]
      ring

private theorem weighted_prefix (m k h : ℕ) (hm : 2 ≤ m) :
    (∑ n ∈ range (2^(k+h)), weight m k n) ≤
      (3 : ℝ)^k + (3 : ℝ)^k / 2 * ∑ j ∈ range h, (3/4)^j := by
  induction h with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, add_zero]
    calc
      _ ≤ ∑ n ∈ range (2^k), (a m n : ℝ) := by
        apply sum_le_sum
        intro n _
        unfold weight
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (radius_pos k).le (radius_lt_one k).le)
      _ ≤ _ := by exact_mod_cast unweighted_prefix m k hm
  | succ h ih =>
    rw [← Nat.add_assoc, prefix_split, sum_range_succ, mul_add, ← add_assoc]
    exact add_le_add ih (weighted_block_upper m k h hm)

private noncomputable def radialValue (m k : ℕ) : ℝ := ∑' n, weight m k n

private theorem radial_upper (m k : ℕ) (hm : 2 ≤ m) :
    radialValue m k ≤ 3 * (3 : ℝ)^k := by
  apply (weight_summable m k).tsum_le_of_sum_range_le
  intro N
  have hN : N ≤ 2^(k+N) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : ∑ j ∈ range N, ((3 : ℝ)/4)^j ≤ 4 := by
    calc
      _ ≤ ∑' j : ℕ, ((3 : ℝ)/4)^j :=
        Summable.sum_le_tsum _ (fun _ _ => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = 4 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ ∑ n ∈ range (2^(k+N)), weight m k n :=
      sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun n _ _ => weight_nonneg m k n)
    _ ≤ _ := (weighted_prefix m k N hm).trans
      (by have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (3 : ℝ)^k / 2); linarith)

private theorem radial_lower (m k : ℕ) (hm : 2 ≤ m) (hk : m-1 ≤ k) :
    Real.exp (-4) * (m : ℝ) * 3^(k-(m-1)) ≤ radialValue m k := by
  calc
    _ ≤ Real.exp (-4) * ((block (a m) 1 k : ℕ) : ℝ) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [block_eq_Ico, mul_one, ← mul_two, ← pow_succ]
      exact_mod_cast (dyadic_bounds m k hm hk).1
    _ = block (fun n => Real.exp (-4) * (a m n : ℝ)) 1 k := by simp [block, mul_sum]
    _ ≤ block (weight m k) 1 k := by
      apply sum_le_sum
      intro j hj
      simp only [weight]
      rw [mul_comm (Real.exp (-4))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply weight_lower
      have hj' := mem_range.mp hj
      simp only [mul_one, pow_succ]
      omega
    _ ≤ radialValue m k := by
      rw [block_eq_Ico]
      exact Summable.sum_le_tsum _ (fun n _ => weight_nonneg m k n) (weight_summable m k)

end RadialGrowth

section Evaluation

private theorem trans_fraction_iff (f : PowerSeries ℚ) :
    Transcendental (RatFunc ℚ) (f : LaurentSeries ℚ) ↔ Transcendental (Polynomial ℚ) f := by
  change (¬ IsAlgebraic (RatFunc ℚ) (f : LaurentSeries ℚ)) ↔ ¬ IsAlgebraic (Polynomial ℚ) f
  rw [← IsFractionRing.isAlgebraic_iff (Polynomial ℚ) (RatFunc ℚ) (LaurentSeries ℚ)]
  apply not_congr
  let emb : PowerSeries ℚ →ₐ[Polynomial ℚ] LaurentSeries ℚ :=
    { toRingHom := HahnSeries.ofPowerSeries ℤ ℚ
      commutes' := fun _ => rfl }
  have he : Function.Injective emb := HahnSeries.ofPowerSeries_injective
  change IsAlgebraic (Polynomial ℚ) (emb f) ↔ IsAlgebraic (Polynomial ℚ) f
  constructor <;> rintro ⟨p, hp, hpf⟩ <;> refine ⟨p, hp, ?_⟩
  · apply he
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact hpf
  · rw [Polynomial.aeval_algHom_apply, hpf, map_zero]

private noncomputable def weightedCoeff (x : ℝ) (f : PowerSeries ℚ) (n : ℕ) : ℝ :=
    (PowerSeries.coeff (R := ℚ) n f : ℝ) * x^n

private theorem weighted_mul (x : ℝ) (f g : PowerSeries ℚ) (n : ℕ) :
    weightedCoeff x (f*g) n =
      ∑ ij ∈ (HasAntidiagonal.antidiagonal n), weightedCoeff x f ij.1 * weightedCoeff x g ij.2 := by
  simp only [weightedCoeff, PowerSeries.coeff_mul, Rat.cast_sum, Rat.cast_mul, sum_mul]
  apply sum_congr rfl
  intro ij h
  have hij : ij.1 + ij.2 = n := by simpa using h
  conv_lhs => rw [← hij, pow_add]
  ring

private noncomputable def absolutelyEvaluable (x : ℝ) : Subalgebra (Polynomial ℚ) (PowerSeries ℚ) where
  carrier := { f | Summable fun n => ‖weightedCoeff x f n‖ }
  mul_mem' {f g} hf hg := by
    simpa only [Set.mem_ofPred_eq, weighted_mul] using
      summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  add_mem' {f g} hf hg := by
    exact (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      simpa [weightedCoeff, Rat.cast_add, add_mul] using
        norm_add_le (weightedCoeff x f n) (weightedCoeff x g n))
  algebraMap_mem' p := by
    apply summable_of_ne_finset_zero (s := p.support)
    intro n hn
    change ‖(PowerSeries.coeff (R := ℚ) n (p : PowerSeries ℚ) : ℝ) * x^n‖ = 0
    rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn]
    simp

private noncomputable def absEval (x : ℝ) : absolutelyEvaluable x →+* ℝ where
  toFun f := ∑' n, weightedCoeff x f.val n
  map_zero' := by simp [weightedCoeff]
  map_one' := by
    have h : (fun n => weightedCoeff x (1 : PowerSeries ℚ) n) = Pi.single 0 1 := by
      ext n
      cases n <;> simp [weightedCoeff, PowerSeries.coeff_one]
    change (∑' n, weightedCoeff x (1 : PowerSeries ℚ) n) = 1
    rw [h, tsum_pi_single]
  map_mul' f g := by
    change (∑' n, weightedCoeff x (f.val * g.val) n) = _
    simp_rw [weighted_mul]
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm f.property g.property).symm
  map_add' f g := by
    simp only [Subalgebra.coe_add, weightedCoeff, map_add, Rat.cast_add, add_mul]
    exact f.property.of_norm.tsum_add g.property.of_norm


private theorem absEval_polynomial (x : ℝ) (p : Polynomial ℚ) :
    absEval x (algebraMap (Polynomial ℚ) (absolutelyEvaluable x) p) =
      p.eval₂ (algebraMap ℚ ℝ) x := by
  change (∑' n, weightedCoeff x (p : PowerSeries ℚ) n) = _
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [tsum_eq_sum (s := p.support)]
  · simp [weightedCoeff, Polynomial.coeff_coe]
  · intro n hn
    simp [weightedCoeff, Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn]

private theorem real_relation (x : ℝ) (f : PowerSeries ℚ) (h : f ∈ absolutelyEvaluable x)
    (p : Polynomial (Polynomial ℚ)) (hp : Polynomial.aeval f p = 0) :
    (∑ i ∈ p.support, (p.coeff i).eval₂ (algebraMap ℚ ℝ) x *
      (∑' n, weightedCoeff x f n)^i) = 0 := by
  let f' : absolutelyEvaluable x := ⟨f, h⟩
  have hp' : Polynomial.aeval f' p = 0 := by
    apply Subtype.ext
    change (absolutelyEvaluable x).val (Polynomial.aeval f' p) = 0
    rw [← Polynomial.aeval_algHom_apply (absolutelyEvaluable x).val]
    exact hp
  have he : absEval x (Polynomial.aeval f' p) = 0 := by rw [hp', map_zero]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at he
  change (∑ i ∈ p.support, (p.coeff i).eval₂ (algebraMap ℚ ℝ) x * (absEval x f')^i) = 0
  simpa only [map_mul, map_pow, absEval_polynomial] using he

end Evaluation

section Dominance

private theorem rate3 (r : ℕ → ℕ) : Function.Injective (fun i => (3 : ℝ)^i / 2^(r i)) := by
  intro i j h
  have he : (3 : ℕ)^i * 2^(r j) = 3^j * 2^(r i) := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp h
  have hz : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_lt (by decide)
  have hf : ∀ x y : ℕ, ((3 : ℕ)^x * 2^y).factorization 3 = x := by
    intro x y
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_three, Nat.factorization_pow, Finsupp.smul_apply, hz]
    simp
  simpa only [hf] using congrArg (fun n : ℕ => n.factorization 3) he

private theorem eventually_sum_ne_zero {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {b : ι → ℝ} (hb : ∀ i ∈ s, 0 < b i) (hinj : Set.InjOn b ↑s)
    {term : ι → ℕ → ℝ}
    (hterm : ∀ i ∈ s, ∃ l u : ℝ, 0 < l ∧
      ∀ᶠ k in atTop, l * (b i)^k ≤ |term i k| ∧ |term i k| ≤ u * (b i)^k) :
    ∀ᶠ k in atTop, (∑ i ∈ s, term i k) ≠ 0 := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image s b hs
  obtain ⟨l, u, hl, hla⟩ := hterm a ha
  have hlim (i) (hi : i ∈ s.erase a) :
      Tendsto (fun k => |term i k| / (b a)^k) atTop (𝓝 0) := by
    obtain ⟨hne, his⟩ := mem_erase.mp hi
    have hlt : b i < b a := lt_of_le_of_ne (hmax i his) (fun h => hne (hinj his ha h))
    obtain ⟨li, ui, _, hti⟩ := hterm i his
    have hbp := hb a ha
    have hip := hb i his
    have hr : Tendsto (fun k : ℕ => (b i / b a)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (hb a ha)).2 hlt)
    apply squeeze_zero' (.of_forall fun k => div_nonneg (abs_nonneg _) (by positivity)) _
      (by simpa using hr.const_mul ui)
    filter_upwards [hti] with k hk
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk.2 (by positivity)
  have hsum : Tendsto (fun k => ∑ i ∈ s.erase a, |term i k| / (b a)^k) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s.erase a) hlim
  have hsmall := (tendsto_order.mp hsum).2 l hl
  filter_upwards [hla, hsmall] with k hk hks hzero
  have hp : 0 < (b a)^k := pow_pos (hb a ha) _
  have hmain : l ≤ |term a k| / (b a)^k := (le_div_iff₀ hp).2 hk.1
  have he := sum_erase_add s (fun i => term i k) ha
  rw [hzero, add_eq_zero_iff_eq_neg] at he
  have habs : |term a k| ≤ ∑ i ∈ s.erase a, |term i k| := by
    simpa [he] using abs_sum_le_sum_abs (fun i => term i k) (s.erase a)
  have hdiv := div_le_div_of_nonneg_right habs hp.le
  rw [sum_div] at hdiv
  exact (not_lt_of_ge (hmain.trans hdiv)) hks

private theorem eventually_eval_ne_zero_of_geometric {x y : ℕ → ℝ} {g B d D L U : ℝ}
    (hg : 0 < g) (hB : 0 < B)
    (hsep : ∀ r : ℕ → ℕ, Function.Injective (fun i => g^(r i) * B^i))
    (hd : 0 < d) (hD : 0 < D) (hL : 0 < L)
    (hlim : Tendsto x atTop (𝓝 1))
    (hx : ∀ᶠ k in atTop, d * g^k ≤ |x k - 1| ∧ |x k - 1| ≤ D * g^k)
    (hy : ∀ᶠ k in atTop, L * B^k ≤ y k ∧ y k ≤ U * B^k)
    (p : Polynomial (Polynomial ℚ)) (hp : p ≠ 0) :
    ∀ᶠ k in atTop, (∑ i ∈ p.support, (p.coeff i).eval₂ (algebraMap ℚ ℝ) (x k) *
      (y k)^i) ≠ 0 := by
  let r : ℕ → ℕ := fun i => (p.coeff i).rootMultiplicity 1
  let b : ℕ → ℝ := fun i => g^(r i) * B^i
  refine eventually_sum_ne_zero (Polynomial.support_nonempty.mpr hp)
    (b := b) (fun i _ => by dsimp [b]; positivity) (hsep r).injOn ?_
  intro i hi
  have hpn := Polynomial.mem_support_iff.mp hi
  obtain ⟨q, hq, hqd⟩ := (p.coeff i).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hpn 1
  have hq1 : q.eval₂ (algebraMap ℚ ℝ) 1 ≠ 0 := by
    rw [Polynomial.eval₂_at_one]
    intro he
    exact hqd (Polynomial.dvd_iff_isRoot.mpr ((algebraMap ℚ ℝ).injective (he.trans (map_zero _).symm)))
  let c : ℝ := |q.eval₂ (algebraMap ℚ ℝ) 1|
  have hc : 0 < c := abs_pos.mpr hq1
  have hqc : Tendsto (fun k => |q.eval₂ (algebraMap ℚ ℝ) (x k)|) atTop (𝓝 c) :=
    ((continuous_abs.comp (q.continuous_eval₂ (algebraMap ℚ ℝ))).continuousAt.tendsto).comp hlim
  have hcl := (tendsto_order.mp hqc).1 (c/2) (by linarith)
  have hcu := (tendsto_order.mp hqc).2 (2*c) (by linarith)
  refine ⟨(c/2)*d^(r i)*L^i, (2*c)*D^(r i)*U^i, by positivity, ?_⟩
  filter_upwards [hx, hy, hcl, hcu] with k hkx hky hql hqu
  have hyp : 0 ≤ y k := le_trans (by positivity) hky.1
  have hident : |(p.coeff i).eval₂ (algebraMap ℚ ℝ) (x k) * y k ^ i| =
      |q.eval₂ (algebraMap ℚ ℝ) (x k)| * |x k - 1| ^ (r i) * y k ^ i := by
    conv_lhs => rw [hq]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_one, map_one, abs_mul, abs_pow, abs_of_nonneg hyp]
    change |x k - 1| ^ (r i) * |q.eval₂ (algebraMap ℚ ℝ) (x k)| * y k ^ i = _
    ac_rfl
  have hrates : (g^k)^(r i) * (B^k)^i = (b i)^k := by
    simp only [b, mul_pow, ← pow_mul, Nat.mul_comm k]
  rw [hident]
  constructor
  · calc
      _ = (c/2) * (d * g^k)^(r i) * (L * B^k)^i := by
        simp only [mul_pow]
        rw [← hrates]
        ring
      _ ≤ _ := by
        gcongr
        · exact hkx.1
        · exact hky.1
  · calc
      _ ≤ (2*c) * (D * g^k)^(r i) * (U * B^k)^i := by
        gcongr
        · exact hkx.2
        · exact hky.2
      _ = _ := by
        simp only [mul_pow]
        rw [← hrates]
        ring

private theorem transcendental_of_discrete_radial (f : PowerSeries ℚ) (x : ℕ → ℝ)
    (hs : ∀ k, f ∈ absolutelyEvaluable (x k))
    {g B d D L U : ℝ} (hg : 0 < g) (hB : 0 < B)
    (hsep : ∀ r : ℕ → ℕ, Function.Injective (fun i => g^(r i) * B^i))
    (hd : 0 < d) (hD : 0 < D) (hL : 0 < L)
    (hlim : Tendsto x atTop (𝓝 1))
    (hx : ∀ᶠ k in atTop, d * g^k ≤ |x k - 1| ∧ |x k - 1| ≤ D * g^k)
    (hy : ∀ᶠ k in atTop, L * B^k ≤ (∑' n, weightedCoeff (x k) f n) ∧
      (∑' n, weightedCoeff (x k) f n) ≤ U * B^k) :
    Transcendental (RatFunc ℚ) (f : LaurentSeries ℚ) := by
  rw [trans_fraction_iff]
  rintro ⟨p, hp, he⟩
  have hr := eventually_eval_ne_zero_of_geometric hg hB hsep hd hD hL hlim hx hy p hp
  exact (hr.and (.of_forall fun k => real_relation (x k) f (hs k) p he)).exists.elim
    (fun _ hk => hk.1 hk.2)


/-- Ordinary generating series with rational coefficients. -/
def indicatorSeries (f : ℕ → ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (f n : ℚ)

private theorem weight_eq (m k n : ℕ) : weightedCoeff (radius k) (indicatorSeries (a m)) n = weight m k n := by
  simp [weightedCoeff, weight, indicatorSeries, PowerSeries.coeff_mk]

private theorem original_series_transcendental (m : ℕ) (hm : 2 ≤ m) :
    Transcendental (RatFunc ℚ) ((indicatorSeries (a m) : PowerSeries ℚ) : LaurentSeries ℚ) := by
  refine transcendental_of_discrete_radial (indicatorSeries (a m)) radius ?_ (g := 1/2) (B := 3)
    (d := 2 * Real.exp (-2)) (D := 2) (L := Real.exp (-4) * (m : ℝ) / 3^(m-1)) (U := 3)
    (by norm_num) (by norm_num) ?_ (by positivity) (by norm_num) ?_ radius_tendsto ?_ ?_
  · intro k
    change Summable fun n => ‖weightedCoeff (radius k) (indicatorSeries (a m)) n‖
    simpa only [weight_eq, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg m k _)] using weight_summable m k
  · intro r
    simpa only [div_pow, one_pow, one_div, one_mul, inv_pow, div_eq_mul_inv, mul_comm] using rate3 r
  · have hmReal : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    positivity
  · filter_upwards with k
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (radius_lt_one k).le)]
    exact gap_bounds k
  · filter_upwards [eventually_ge_atTop (m-1)] with k hk
    simp_rw [weight_eq]
    change (Real.exp (-4) * (m : ℝ) / 3^(m-1)) * 3^k ≤ radialValue m k ∧
      radialValue m k ≤ 3 * (3 : ℝ)^k
    refine ⟨?_, radial_upper m k hm⟩
    have hp : (3 : ℝ)^k = 3^(k-(m-1)) * 3^(m-1) := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hp]
    convert radial_lower m k hm hk using 1
    field_simp

end Dominance

/-- The all-moduli original-indicator transcendence clause of Ding's Question 5. -/
theorem ding_q5_original_indicator (m : ℕ) (hm : 2 ≤ m) (f : ℕ → ℕ)
    (hf : OriginalRecurrence m f) :
    Transcendental (RatFunc ℚ) (indicatorSeries f : LaurentSeries ℚ) ∧
      ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 → Polynomial.aeval (indicatorSeries f) P ≠ 0 := by
  rw [eq_a_of_original m f hf]
  have h := original_series_transcendental m hm
  refine ⟨h, fun P hP hzero => ?_⟩
  exact (trans_fraction_iff _).mp h ⟨P, hP, hzero⟩

end D5.S1.Recurrence.DingOriginalIndicator
