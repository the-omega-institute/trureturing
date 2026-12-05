/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanUniformDepthDeficit
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanUniformDepthDeficit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Sum]
   utility: none
   digest: Bound the deficit of the repeated depth rate uniformly in the spectral argument. -/

import Mathlib.Data.Nat.Choose.Sum
import D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing

/-! # Finite-order deficit at the maximal depth rate -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit

open NymanFiniteGapMovingDepth NymanCriticalPairing
open Filter
open scoped BigOperators
local notation "P" => positiveRemainder
local notation "R" => reciprocalProduct
local notation "W" => binomialWeight

private theorem one_rate_sum_identity (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (1 + s) * P (1 :: T) n s =
      (∑ j ∈ Finset.range n, P T j 0) + P T n s := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, positiveRemainder.eq_1,
      reciprocalProduct, List.map_cons, List.prod_cons, mul_one]
    field_simp [show 1 + s ≠ 0 by positivity]
  | succ n ih =>
    rw [positiveRemainder.eq_3, one_mul, mul_add, ih, Finset.sum_range_succ]
    have h := positiveRemainder_difference T hT s hs n
    linear_combination -h

private theorem hasSum_tail_zero (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    HasSum (fun n : ℕ => P T n 0) (R T (-1)) := by
  have hpos (n : ℕ) := positiveRemainder_nonneg T (fun t ht => (hT t ht).1) 0 le_rfl n
  apply (hasSum_iff_tendsto_nat_of_nonneg hpos _).2
  apply (Filter.tendsto_add_atTop_iff_nat 1).1
  have h := (normalizedRemainder_limit_and_bound (show (0 : ℝ) < 1 by norm_num)
    hT 0 (List.Perm.refl (1 :: T)) 0 le_rfl).1
  have hlim : Filter.Tendsto (fun n : ℕ => P (1 :: T) n 0) Filter.atTop
      (nhds (R T (-1))) := by simpa [binomialWeight] using h
  exact hlim.congr fun n => by
    simpa only [add_zero, one_mul, Finset.sum_range_succ (n := n)] using
      one_rate_sum_identity T (fun t ht => (hT t ht).1) le_rfl n

private theorem exists_larger_rate (T : List ℝ) (hT : ∀ t ∈ T, t < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t ∈ T, t < ρ := by
  induction T with
  | nil => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | cons x T ih =>
    obtain ⟨ρ, hρ, hρ', hall⟩ := ih (fun t ht => hT t (List.mem_cons_of_mem x ht))
    let u := max x ρ
    have hu : u < 1 := max_lt (hT x (List.mem_cons_self ..)) hρ'
    refine ⟨(u + 1) / 2, by linarith [le_max_right x ρ], by linarith, ?_⟩
    have hx : x ≤ u := le_max_left x ρ
    have hρu : ρ ≤ u := le_max_right x ρ
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · linarith
    · linarith [hall t ht]

private theorem subcritical_geometric_majorant (T : List ℝ)
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    ∃ M ρ : ℝ, 0 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n, P T n 0 ≤ M * ρ ^ n := by
  obtain ⟨ρ, hρ, hρ', hlarge⟩ := exists_larger_rate T (fun t ht => (hT t ht).2)
  let U := T.map (· / ρ)
  have hU : ∀ t ∈ U, 0 ≤ t ∧ t < 1 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨div_nonneg (hT u hu).1 hρ.le, (div_lt_one hρ).2 (hlarge u hu)⟩
  have hm : U.map (ρ * ·) = T := by
    have hc (x : ℝ) : ρ * (x / ρ) = x := by field_simp
    simp [U, List.map_map, Function.comp_def, hc]
  let M := ∑' n : ℕ, P U n 0
  have hUₙ (n : ℕ) := positiveRemainder_nonneg U (fun t ht => (hU t ht).1) 0 le_rfl n
  have hsum := (hasSum_tail_zero U hU).summable
  refine ⟨M, ρ, tsum_nonneg hUₙ, hρ, hρ', ?_⟩
  intro n
  have hp : P U n 0 ≤ M := hsum.le_tsum n (fun i _ => hUₙ i)
  conv_lhs => rw [← hm, positiveRemainder_scale, mul_zero]
  exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hρ.le n)).trans_eq (mul_comm _ _)

private theorem unit_rate_deficit_geometric (T : List ℝ)
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    ∃ A ρ : ℝ, 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      R T (-1) - (1 + s) * P (1 :: T) n s ≤ A * ρ ^ n := by
  obtain ⟨M, ρ, hM, hρ, hρ', hmajor⟩ := subcritical_geometric_majorant T hT
  have hpos (t : ℝ) (ht : t ∈ T) := (hT t ht).1
  have htotal := hasSum_tail_zero T hT
  have hsum := htotal.summable
  refine ⟨M * (1 - ρ)⁻¹, ρ, by positivity, hρ, hρ', ?_⟩
  intro n s hs
  have htail : R T (-1) - ∑ j ∈ Finset.range n, P T j 0 =
      ∑' m : ℕ, P T (m + n) 0 := by
    have heq := hsum.sum_add_tsum_nat_add n
    rw [htotal.tsum_eq] at heq
    linarith
  rw [one_rate_sum_identity T hpos hs n]
  calc
    _ ≤ R T (-1) - ∑ j ∈ Finset.range n, P T j 0 :=
      sub_le_sub_left (le_add_of_nonneg_right (positiveRemainder_nonneg T hpos s hs n)) _
    _ = ∑' m : ℕ, P T (m + n) 0 := htail
    _ ≤ ∑' m : ℕ, (M * ρ ^ n) * ρ ^ m := by
      have hg := (summable_geometric_of_lt_one hρ.le hρ').mul_left (M * ρ ^ n)
      refine ((summable_nat_add_iff n).2 hsum).tsum_le_tsum (fun m => ?_) hg
      calc
        _ ≤ M * ρ ^ (m + n) := hmajor _
        _ = _ := by rw [pow_add]; ring
    _ = M * (1 - ρ)⁻¹ * ρ ^ n := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ.le hρ']
      ring

private noncomputable def depthDeficit (T : List ℝ) (d n : ℕ) (s : ℝ) : ℝ :=
  R T (-1) * W d n - (1 + s) * P (List.replicate (d + 1) 1 ++ T) n s

private theorem range_sum_binomialWeight (d n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), W d j = W (d + 1) n := by
  unfold binomialWeight
  exact_mod_cast Nat.sum_range_add_choose n d

private theorem one_rate_weighted_prefix (U : List ℝ) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) :
    (1 + s) * P (1 :: U) n s =
      (∑ j ∈ Finset.range (n + 1), (1 + s) * P U j s) - s * P U 0 s := by
  induction n with
  | zero =>
    have hzero : (1 + s) * P (1 :: U) 0 s = P U 0 s := by
      simp only [positiveRemainder.eq_1, reciprocalProduct, List.map_cons, List.prod_cons, mul_one]
      field_simp [show 1 + s ≠ 0 by positivity]
    rw [hzero]
    simp only [Nat.zero_add, Finset.sum_range_one]
    ring
  | succ n ih =>
    rw [positiveRemainder.eq_3, one_mul, mul_add, ih, Finset.sum_range_succ (n := n + 1)]
    ring

private theorem depthDeficit_step (T : List ℝ) {s : ℝ} (hs : 0 ≤ s) (d n : ℕ) :
    depthDeficit T (d + 1) n s =
      (∑ j ∈ Finset.range (n + 1), depthDeficit T d j s) +
        s * P (List.replicate (d + 1) 1 ++ T) 0 s := by
  let U := List.replicate (d + 1) (1 : ℝ) ++ T
  unfold depthDeficit
  change R T (-1) * W (d + 1) n - (1 + s) * P (1 :: U) n s = _
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, range_sum_binomialWeight]
  rw [one_rate_weighted_prefix U hs n, ← Finset.mul_sum]
  ring

private theorem depth_boundary_le (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t)
    {s : ℝ} (hs : 0 ≤ s) (d : ℕ) :
    s * P (List.replicate (d + 1) 1 ++ T) 0 s ≤ 1 := by
  let U := List.replicate d (1 : ℝ) ++ T
  have hU : ∀ t ∈ U, 0 ≤ t := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · rw [List.eq_of_mem_replicate h]
      exact zero_le_one
    · exact hT t h
  have hle : P U 0 s ≤ 1 := by
    have h := positiveRemainder_difference U hU s hs 0
    have hz : P U 0 0 = 1 := by simp [positiveRemainder, reciprocalProduct]
    rw [hz] at h
    linarith [mul_nonneg hs (positiveRemainder_nonneg U hU s hs 1)]
  have heq := one_rate_sum_identity U hU hs 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add] at heq
  change s * P (1 :: U) 0 s ≤ 1
  linarith [positiveRemainder_nonneg (1 :: U) (by simpa using hU) s hs 0]

private theorem sum_geometric_le (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ρ ^ j) ≤ (1 - ρ)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hρ hρ']
  exact (summable_geometric_of_lt_one hρ hρ').sum_le_tsum _ (fun j _ => pow_nonneg hρ j)

private theorem depthDeficit_degree {T : List ℝ} (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      depthDeficit T (d + 1) n s ≤ C * W d n := by
  have hpos (t : ℝ) (ht : t ∈ T) := (hT t ht).1
  induction d with
  | zero =>
    obtain ⟨A, ρ, hA, hρ, hρ', hbase⟩ := unit_rate_deficit_geometric T hT
    refine ⟨A * (1 - ρ)⁻¹ + 1, by positivity, ?_⟩
    intro n s hs
    have hterm (j : ℕ) : depthDeficit T 0 j s ≤ A * ρ ^ j := by
      simpa [depthDeficit, binomialWeight] using hbase j s hs
    rw [depthDeficit_step T hs 0 n, show W 0 n = 1 by simp [binomialWeight], mul_one]
    calc
      _ ≤ (∑ j ∈ Finset.range (n + 1), A * ρ ^ j) + 1 :=
        add_le_add (Finset.sum_le_sum fun j _ => hterm j) (depth_boundary_le T hpos hs 0)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (sum_geometric_le ρ hρ.le hρ' n) hA) _
  | succ d ih =>
    obtain ⟨C, hC, hbase⟩ := ih
    refine ⟨C + 1, by positivity, ?_⟩
    intro n s hs
    rw [depthDeficit_step T hs (d + 1) n]
    calc
      _ ≤ (∑ j ∈ Finset.range (n + 1), C * W d j) + 1 :=
        add_le_add (Finset.sum_le_sum fun j _ => hbase j s hs) (depth_boundary_le T hpos hs (d + 1))
      _ = C * W (d + 1) n + 1 := by rw [← Finset.mul_sum, range_sum_binomialWeight]
      _ ≤ (C + 1) * W (d + 1) n := by
        rw [add_mul, one_mul]
        exact add_le_add_right (binomialWeight_one_le (d + 1) n) _

private theorem nat_mul_binomialWeight_le (d n : ℕ) :
    ((n : ℝ) + 1) * W d n ≤ ((d : ℝ) + 1) * W (d + 1) n := by
  have hnat : (n + d + 1) * (n + d).choose d = (n + (d + 1)).choose (d + 1) * (d + 1) := by
    simpa only [Nat.add_assoc] using Nat.add_one_mul_choose_eq (n + d) d
  have h := show ((n : ℝ) + d + 1) * W d n = W (d + 1) n * ((d : ℝ) + 1) by
    unfold binomialWeight
    exact_mod_cast hnat
  rw [mul_comm ((d : ℝ) + 1), ← h]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d])
    (zero_le_one.trans (binomialWeight_one_le d n))

private theorem depthDeficit_weighted (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      ((n : ℝ) + 1) * depthDeficit T d n s ≤ C * W d n := by
  cases d with
  | zero =>
    obtain ⟨A, ρ, hA, hρ, hρ', hbase⟩ := unit_rate_deficit_geometric T hT
    refine ⟨A * (1 - ρ)⁻¹, by positivity, ?_⟩
    intro n s hs
    have hmain : depthDeficit T 0 n s ≤ A * ρ ^ n := by
      simpa [depthDeficit, binomialWeight] using hbase n s hs
    have hpow : ((n : ℝ) + 1) * ρ ^ n ≤ (1 - ρ)⁻¹ := by
      calc
        _ = ∑ _j ∈ Finset.range (n + 1), ρ ^ n := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (n + 1), ρ ^ j :=
          Finset.sum_le_sum fun j hj =>
            pow_le_pow_of_le_one hρ.le hρ'.le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        _ ≤ _ := sum_geometric_le ρ hρ.le hρ' n
    rw [show W 0 n = 1 by simp [binomialWeight], mul_one]
    calc
      _ ≤ ((n : ℝ) + 1) * (A * ρ ^ n) := mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = A * (((n : ℝ) + 1) * ρ ^ n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hA
  | succ d =>
    obtain ⟨C, hC, hbase⟩ := depthDeficit_degree hT d
    refine ⟨C * ((d : ℝ) + 1), by positivity, ?_⟩
    intro n s hs
    calc
      _ ≤ ((n : ℝ) + 1) * (C * W d n) :=
        mul_le_mul_of_nonneg_left (hbase n s hs) (by positivity)
      _ = C * (((n : ℝ) + 1) * W d n) := by ring
      _ ≤ C * (((d : ℝ) + 1) * W (d + 1) n) :=
        mul_le_mul_of_nonneg_left (nat_mul_binomialWeight_le d n) hC
      _ = _ := by ring

/-- The deficit relative to the dominant depth rate is uniformly O(1/(n+1)). -/
theorem normalizedRemainder_uniform_deficit {tail : List ℝ} {b : ℝ}
    (hb : 0 < b) (ht : ∀ r ∈ tail, 0 ≤ r ∧ r < b) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : List ℝ), D.Perm (List.replicate (d + 1) b ++ tail) →
      ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
        let E := R (tail.map (· / b)) (-1) -
          (1 + b * s) * (P D n s / (b ^ n * W d n))
        0 ≤ E ∧ E ≤ C / ((n : ℝ) + 1) := by
  let T := tail.map (· / b)
  have hT : ∀ r ∈ T, 0 ≤ r ∧ r < 1 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨div_nonneg (ht x hx).1 hb.le, (div_lt_one hb).2 (ht x hx).2⟩
  obtain ⟨C, hC, hbound⟩ := depthDeficit_weighted T hT d
  refine ⟨C, hC, ?_⟩
  intro D hp n s hs
  dsimp only
  have hspec : 0 < 1 + b * s := by positivity
  constructor
  · have h := ((normalizedRemainder_limit_and_bound hb ht d hp s hs).2 n).2
    exact sub_nonneg.mpr (by
      simpa only [mul_comm (1 + b * s)] using (le_div_iff₀ hspec).1 h)
  · have hD : ∀ t ∈ D, 0 ≤ t := by
      intro x hx
      rcases List.mem_append.mp (hp.mem_iff.mp hx) with h | h
      · rw [List.eq_of_mem_replicate h]
        exact hb.le
      · exact (ht x h).1
    let U := List.replicate (d + 1) (1 : ℝ) ++ T
    have hmap : U.map (b * ·) = List.replicate (d + 1) b ++ tail := by
      have hcancel (x : ℝ) : b * (x / b) = x := by field_simp
      simp [U, T, List.map_append, List.map_replicate, List.map_map, Function.comp_def, hcancel]
    rw [positiveRemainder_perm hp hD s hs, ← hmap, positiveRemainder_scale,
      mul_div_mul_left _ _ (pow_ne_zero _ hb.ne')]
    have hweight : 0 < W d n := lt_of_lt_of_le zero_lt_one (binomialWeight_one_le d n)
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have h := hbound n (b * s) (mul_nonneg hb.le hs)
    simp only [depthDeficit] at h
    apply (le_div_iff₀ hn).2
    apply le_of_mul_le_mul_right _ hweight
    convert h using 1
    field_simp
    ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit
