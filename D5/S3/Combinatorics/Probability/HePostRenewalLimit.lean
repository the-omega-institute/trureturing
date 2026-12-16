/- GID: D5/S3/Combinatorics/Probability/HePostRenewalLimit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/HePostRenewalLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-endpoint normalization for the He–Post greedy binary queue. -/

import D5.S3.Combinatorics.Probability.HePostStageLaw
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Central

/-! The fixed-endpoint normalization is given in He and Post, arXiv:2512.12077v1, Section 5. -/

namespace D5.S3.Combinatorics.Probability.HePostGreedyQueue

open Filter Finset
open scoped Topology

private theorem u_eq_centralBinom (t : ℕ) :
    u t = (t.centralBinom : ℝ) / (4 : ℝ) ^ t := by
  rw [u, q, card_ending_empty, Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num

private theorem u_pos (t : ℕ) : 0 < u t := by
  rw [u_eq_centralBinom]
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos t) (by positivity)

/-- The normalization assigns limit one to the empty queue. -/
theorem tendsto_normalized_empty :
    Tendsto (fun t : ℕ => q (2 * t) [] / q (2 * t) []) atTop (𝓝 1) := by
  change Tendsto (fun t => u t / u t) atTop (𝓝 1)
  simpa only [div_self (u_pos _).ne'] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

private theorem u_succ (n : ℕ) :
    u (n + 1) = u n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [u_eq_centralBinom, pow_succ (4 : ℝ)]
  field_simp
  linarith

private theorem u_sq_bounds (n : ℕ) :
    u n ^ 2 * ((n : ℝ) + 1) ≤ 1 ∧ 1 ≤ u n ^ 2 * (4 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [u_eq_centralBinom]
  | succ n ih =>
    have hup : ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * ((n : ℝ) + 2) ≤
        (n : ℝ) + 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hlo : 4 * (n : ℝ) + 1 ≤
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * (4 * ((n : ℝ) + 1) + 1) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      ring_nf
      linarith
    constructor
    · rw [u_succ, mul_pow, mul_assoc, Nat.cast_succ, add_assoc]
      simpa only [one_add_one_eq_two] using (mul_le_mul_of_nonneg_left hup (sq_nonneg _)).trans ih.1
    · rw [u_succ, mul_pow, mul_assoc, Nat.cast_succ]
      exact ih.2.trans (mul_le_mul_of_nonneg_left hlo (sq_nonneg _))

private noncomputable def scale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 1)

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private theorem scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

private theorem u_mul_scale_bounds (n : ℕ) :
    1 / 2 ≤ u n * scale n ∧ u n * scale n ≤ 1 := by
  have hpos := u_pos n
  have hs := scale_pos n
  have hup : (u n * scale n) ^ 2 ≤ 1 := by
    rw [mul_pow, scale_sq]
    exact (u_sq_bounds n).1
  have hlo : 1 ≤ 4 * (u n * scale n) ^ 2 := by
    rw [mul_pow, scale_sq, mul_left_comm]
    exact (u_sq_bounds n).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  constructor <;> nlinarith [mul_pos hpos hs]

private theorem choose_shift_le (j s : ℕ) :
    (2 * j + s).choose j ≤ 2 ^ s * (2 * j).choose j := by
  induction s with
  | zero => simp
  | succ s ih =>
    let n := 2 * j + s
    have hbound : (n + 1).choose j ≤ 2 * n.choose j := by
      refine Nat.le_of_mul_le_mul_right ?_ (by dsimp [n]; omega : 0 < n + 1 - j)
      rw [← Nat.choose_mul_succ_eq]
      calc
        n.choose j * (n + 1) ≤ n.choose j * (2 * (n + 1 - j)) := by
          apply Nat.mul_le_mul_left
          dsimp [n]
          omega
        _ = (2 * n.choose j) * (n + 1 - j) := by ring
    calc
      _ ≤ 2 * n.choose j := hbound
      _ ≤ 2 * (2 ^ s * (2 * j).choose j) := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ]; ring

private theorem ballot_difference (j ell : ℕ) (he : 0 < ell) :
    let n := 2 * j + (ell - 1)
    (n.choose j - n.choose (j + ell)) * (j + ell) = n.choose j * ell := by
  let n := 2 * j + (ell - 1)
  change (n.choose j - n.choose (j + ell)) * (j + ell) = n.choose j * ell
  have hj : j + ell - 1 + 1 = j + ell := by omega
  have hd : n - (j + ell - 1) = j := by dsimp [n]; omega
  have hsym : n.choose (j + ell - 1) = n.choose j :=
    Nat.choose_symm_of_eq_add (by dsimp [n]; omega)
  have hm := Nat.choose_succ_right_eq n (j + ell - 1)
  rw [hj, hd, hsym] at hm
  rw [Nat.sub_mul, hm, Nat.mul_add, Nat.add_sub_cancel_left]

private theorem r_nonneg (j : ℕ) (queue : List Bool) : 0 ≤ r j queue := by
  unfold r
  positivity

private theorem r_le_ballot (j : ℕ) (queue : List Bool) (hn : queue ≠ []) :
    r j queue ≤ ((queue.length : ℝ) / ((j : ℝ) + queue.length)) * u j := by
  let ell := queue.length
  let n := 2 * j + (ell - 1)
  let d := n.choose j - n.choose (j + ell)
  have he : 0 < ell := List.length_pos_iff.mpr hn
  have hlen : 2 * j + queue.length = n + 1 := by dsimp [n, ell] at *; omega
  have hcard : (Nat.card (ExcursionEnding (2 * j + queue.length) queue) : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast card_excursionEnding_le_ballot j queue hn
  have hb : (d : ℝ) * ((j : ℝ) + ell) = ((n.choose j : ℕ) : ℝ) * ell := by
    exact_mod_cast ballot_difference j ell he
  have hps : 0 < (j : ℝ) + ell := by positivity
  have hpow : (2 : ℝ) ^ n = (4 : ℝ) ^ j * (2 : ℝ) ^ (ell - 1) := by
    dsimp [n]
    rw [pow_add, pow_mul]
    norm_num
  have hchoose : (n.choose j : ℝ) ≤ (2 : ℝ) ^ (ell - 1) * (j.centralBinom : ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast choose_shift_le j (ell - 1)
  calc
    r j queue ≤ (2 * (d : ℝ)) / (2 : ℝ) ^ (2 * j + queue.length) :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = (ell / ((j : ℝ) + ell)) *
        ((n.choose j : ℝ) / ((4 : ℝ) ^ j * (2 : ℝ) ^ (ell - 1))) := by
      rw [hlen, pow_succ, hpow]
      field_simp
      linarith
    _ ≤ _ := by
      rw [u_eq_centralBinom]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ((2 : ℝ) ^ (ell - 1) * (j.centralBinom : ℝ)) /
            ((4 : ℝ) ^ j * (2 : ℝ) ^ (ell - 1)) :=
          div_le_div_of_nonneg_right hchoose (by positivity)
        _ = _ := by field_simp

private theorem r_decay (j : ℕ) (queue : List Bool) (hn : queue ≠ []) :
    r j queue ≤ (queue.length : ℝ) / (((j : ℝ) + 1) * scale j) := by
  have h := r_le_ballot j queue hn
  have hu := (u_mul_scale_bounds j).2
  have he : (1 : ℝ) ≤ queue.length := by
    exact_mod_cast List.length_pos_iff.mpr hn
  calc
    r j queue ≤ ((queue.length : ℝ) / ((j : ℝ) + queue.length)) * u j := h
    _ ≤ ((queue.length : ℝ) / ((j : ℝ) + 1)) * (1 / scale j) := by
      apply mul_le_mul _ ((le_div_iff₀ (scale_pos j)).mpr hu) (u_pos j).le
        (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by rw [div_mul_div_comm, mul_one]

private theorem tendsto_u_ratio (j : ℕ) :
    Tendsto (fun t => u (t - j) / u t) atTop (𝓝 1) := by
  have hone : Tendsto (fun t : ℕ => u t / u (t + 1)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun t : ℕ => 2 * (t : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have hlim : Tendsto (fun t : ℕ => (1 : ℝ) + (2 * (t : ℝ) + 1)⁻¹)
        atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hbase.inv_tendsto_atTop
    have he (t : ℕ) : u t / u (t + 1) = 1 + (2 * (t : ℝ) + 1)⁻¹ := by
      rw [u_succ]
      have hu := (u_pos t).ne'
      field_simp
      ring
    simpa only [add_zero, ← he] using
      (hlim : Tendsto (fun t : ℕ => (1 : ℝ) + (2 * (t : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)))
  induction j with
  | zero => simpa only [Nat.sub_zero, div_self (u_pos _).ne'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  | succ j ih =>
    have hlim := ih.mul (hone.comp (tendsto_sub_atTop_nat (j + 1)))
    rw [one_mul] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (j + 1)] with t ht
    dsimp only [Function.comp_apply]
    rw [show t - (j + 1) + 1 = t - j by omega]
    field_simp [(u_pos t).ne', (u_pos (t - j)).ne']

private theorem scale_le_twice (i j : ℕ) (h : i + 1 ≤ 2 * (j + 1)) :
    scale i ≤ 2 * scale j := by
  have hh : (i : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by exact_mod_cast h
  nlinarith [scale_sq i, scale_sq j, scale_pos i, scale_pos j]

private theorem u_ratio_le (t j : ℕ) :
    u (t - j) / u t ≤ 2 * scale t / scale (t - j) := by
  have hu := (u_mul_scale_bounds t).1
  have hv := (u_mul_scale_bounds (t - j)).2
  rw [div_le_div_iff₀ (u_pos _) (scale_pos _)]
  have he := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

private theorem sum_recip_scale (t : ℕ) :
    (∑ j ∈ range (t + 1), 1 / scale j) ≤ 2 * scale t := by
  induction t with
  | zero => norm_num [scale]
  | succ t ih =>
    rw [sum_range_succ]
    have hpos := scale_pos (t + 1)
    have hmono : scale t ≤ scale (t + 1) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hdiff : 1 / scale (t + 1) ≤ 2 * (scale (t + 1) - scale t) := by
      rw [div_le_iff₀ hpos]
      have hp := mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hmono)
      have h₁ := scale_sq t
      have h₂ := scale_sq (t + 1)
      push_cast at h₂
      nlinarith
    linarith

private theorem summable_recip_linear_scale :
    Summable (fun j : ℕ => 1 / (((j : ℝ) + 1) * scale j)) := by
  have hs := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)
  convert hs using 1
  funext j
  rw [abs_of_pos (by positivity), scale, Real.sqrt_eq_rpow,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_one]

/-- First-excursion visit probabilities at a nonempty fixed queue form a summable series. -/
theorem summable_r (queue : List Bool) (hn : queue ≠ []) : Summable (fun j => r j queue) := by
  have hsum := summable_recip_linear_scale.mul_left (queue.length : ℝ)
  exact hsum.of_nonneg_of_le (fun j => r_nonneg j queue)
    (fun j => by simpa only [div_eq_mul_inv, one_mul] using r_decay j queue hn)

private theorem high_term_le (queue : List Bool) (hn : queue ≠ []) (t j : ℕ)
    (hj : t < 2 * j) :
    u (t - j) / u t * r j queue ≤
      (8 * (queue.length : ℝ) / ((t : ℝ) + 1)) * (1 / scale (t - j)) := by
  have hs : scale t ≤ 2 * scale j := scale_le_twice t j (by omega)
  have hlin : ((t : ℝ) + 1) / 2 ≤ (j : ℝ) + 1 := by
    have hnat : t + 1 ≤ 2 * (j + 1) := by omega
    have hreal : (t : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hpos := scale_pos j
  have hpos' := scale_pos (t - j)
  calc
    _ ≤ (2 * scale t / scale (t - j)) *
        ((queue.length : ℝ) / (((j : ℝ) + 1) * scale j)) := by
      have ht := scale_pos t
      exact mul_le_mul (u_ratio_le t j) (r_decay j queue hn) (r_nonneg j queue) (by positivity)
    _ ≤ (2 * (2 * scale j) / scale (t - j)) *
        ((queue.length : ℝ) / ((((t : ℝ) + 1) / 2) * scale j)) := by
      gcongr
    _ = _ := by field_simp; ring

/-- For any fixed nonempty queue, the normalized ending probability tends to
the sum of its first-excursion visit probabilities. -/
theorem tendsto_normalized_queue (queue : List Bool) (hn : queue ≠ []) :
    Tendsto (fun t => q (2 * t + queue.length) queue / u t) atTop
      (𝓝 (∑' j, r j queue)) := by
  let term (t j : ℕ) : ℝ := u (t - j) / u t * r j queue
  let low (t j : ℕ) : ℝ := if 2 * j ≤ t then term t j else 0
  let high (t j : ℕ) : ℝ := if 2 * j ≤ t then 0 else term t j
  have hsum : Summable (fun j : ℕ => 4 * (queue.length : ℝ) /
      (((j : ℝ) + 1) * scale j)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using
      summable_recip_linear_scale.mul_left (4 * (queue.length : ℝ))
  have hlow : Tendsto (fun t => ∑' j, low t j) atTop (𝓝 (∑' j, r j queue)) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro j
      have hlim := (tendsto_u_ratio j).mul_const (r j queue)
      rw [one_mul] at hlim
      apply hlim.congr'
      filter_upwards [eventually_ge_atTop (2 * j)] with t ht
      simp [low, term, ht]
    · filter_upwards with t j
      by_cases hj : 2 * j ≤ t
      · have hs := scale_le_twice t (t - j) (by omega)
        have hratio := (u_ratio_le t j).trans
          (show 2 * scale t / scale (t - j) ≤ 4 by
            rw [div_le_iff₀ (scale_pos _)]
            linarith)
        have hnonneg : 0 ≤ term t j :=
          mul_nonneg (div_nonneg (u_pos (t - j)).le (u_pos t).le) (r_nonneg j queue)
        rw [show low t j = term t j by simp [low, hj], Real.norm_eq_abs,
          abs_of_nonneg hnonneg]
        calc
          term t j ≤ 4 * r j queue := mul_le_mul_of_nonneg_right hratio (r_nonneg j queue)
          _ ≤ _ := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (r_decay j queue hn) (by norm_num)
      · simp [low, hj]
        have hs := scale_pos j
        positivity
  have hhigh : Tendsto (fun t => ∑ j ∈ range (t + 1), high t j) atTop (𝓝 0) := by
    have hs : Tendsto scale atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun t => (16 * (queue.length : ℝ)) / scale t) atTop (𝓝 0) :=
      hs.const_div_atTop _
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro t
      apply sum_nonneg
      intro j _
      by_cases hj : 2 * j ≤ t
      · simp [high, hj]
      · simp only [high, ite_eq_right hj, term]
        exact mul_nonneg (div_nonneg (u_pos (t - j)).le (u_pos t).le) (r_nonneg j queue)
    · intro t
      calc
        _ ≤ ∑ j ∈ range (t + 1), (8 * (queue.length : ℝ) / ((t : ℝ) + 1)) *
            (1 / scale (t - j)) := by
          apply sum_le_sum
          intro j _
          by_cases hj : 2 * j ≤ t
          · simp [high, hj]
            have hs := scale_pos (t - j)
            positivity
          · simpa only [high, ite_eq_right hj] using high_term_le queue hn t j (by omega)
        _ = (8 * (queue.length : ℝ) / ((t : ℝ) + 1)) *
            (∑ j ∈ range (t + 1), 1 / scale j) := by
          rw [mul_sum]
          exact (sum_range_reflect
            (fun j => (8 * (queue.length : ℝ) / ((t : ℝ) + 1)) * (1 / scale j)) (t + 1))
        _ ≤ (8 * (queue.length : ℝ) / ((t : ℝ) + 1)) * (2 * scale t) := by
          gcongr
          exact sum_recip_scale t
        _ = _ := by
          rw [← scale_sq]
          have hp := (scale_pos t).ne'
          field_simp
          ring
  have hlim := hlow.add hhigh
  rw [add_zero] at hlim
  apply hlim.congr
  intro t
  rw [q_renewal, div_eq_mul_inv, sum_mul, sum_fin_eq_sum_range]
  have hcut : ∑' j, low t j = ∑ j ∈ range (t + 1), low t j := by
    apply tsum_eq_sum
    intro j h
    have he : ¬ 2 * j ≤ t := by simp at h; omega
    simp [low, he]
  rw [hcut, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hjmem
  have hjle := Nat.lt_succ_iff.mp (mem_range.mp hjmem)
  by_cases hj : 2 * j ≤ t <;> simp [low, high, term, hj, hjle, div_eq_mul_inv, mul_right_comm]

end D5.S3.Combinatorics.Probability.HePostGreedyQueue
