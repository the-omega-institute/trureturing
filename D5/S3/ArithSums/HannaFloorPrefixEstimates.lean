/- GID: D5/S3/ArithSums/HannaFloorPrefixEstimates
   generality: I
   mirror-B: D5/B/S3/ArithSums/HannaFloorPrefixEstimates
   mirror-E: none(waiver:symbolic-floor-prefixValue-estimates)
   anchors: []
   utility: none
   digest: Sharp bounds for floor prefix products and weighted root limits. -/

import D5.S3.ArithSums.HannaA075885FloorGrowth
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Finite bounds and weighted limits for Hanna's floor prefix products -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ArithSums.HannaFloorPrefixEstimates

open Finset Filter Topology
open scoped BigOperators Asymptotics
open HannaA075885FloorGrowth
open D5.S3.Arith.Coding.ResidueCodeDynamicRange (prefixProduct)

private noncomputable abbrev prefixValue (n m : ℕ) : ℝ :=
  (prefixProduct (fun k => n / (k + 1)) m : ℝ)

private theorem prefix_succ (n m : ℕ) :
    prefixValue n (m + 1) = prefixValue n m * (n / (m + 1) : ℕ) := by
  simp only [prefixValue, prefixProduct, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    Nat.cast_mul]

private theorem prefix_positive (n m : ℕ) (hm : m ≤ n) : 0 < prefixValue n m :=
  Nat.cast_pos.mpr (prefix_pos n m hm)

private theorem a_eq_sum (n : ℕ) : (a n : ℝ) = ∑ m ∈ range (n + 1), prefixValue n m := by
  rw [a, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  simp_rw [prefixValue, ← prefix_correspondence, ← Ico_add_one_right_eq_Icc]
  rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ n + 1)]
  simp [prefixProduct]

private noncomputable def deficit (n m : ℕ) : ℝ :=
  1 - (∑ i ∈ range m, prefixValue n i) / prefixValue n m

private theorem deficit_step {n m : ℕ} (hm : m ≤ n) (hq : 0 < n / (m + 1)) :
    deficit n (m + 1) = 1 - (2 - deficit n m) / (n / (m + 1) : ℕ) := by
  have hp := prefix_positive n m hm
  have hq' : 0 < ((n / (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hq
  unfold deficit
  rw [sum_range_succ, prefix_succ]
  field_simp
  ring

private theorem two_le_quotient {n k : ℕ} (hk : 0 < k) (hkh : k ≤ n / 2) :
    2 ≤ n / k :=
  (Nat.le_div_iff_mul_le hk).mpr (by omega)

private theorem deficit_pos_le (n m : ℕ) (hm : m ≤ n / 2) :
    0 < deficit n m ∧ deficit n m ≤ 1 := by
  induction m with
  | zero => simp [deficit]
  | succ m ih =>
    obtain ⟨hpos, hle⟩ := ih (by omega)
    have htwo := two_le_quotient (by omega : 0 < m + 1) hm
    have hq : 0 < n / (m + 1) := by omega
    have htwo' : (2 : ℝ) ≤ (n / (m + 1) : ℕ) := by exact_mod_cast htwo
    have hq' : 0 < ((n / (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hq
    rw [deficit_step (by omega) hq]
    exact ⟨sub_pos.mpr ((div_lt_iff₀ hq').mpr (by linarith)),
      sub_le_self _ (div_nonneg (by linarith) hq'.le)⟩

private theorem deficit_two_block (n d : ℕ) (hd : n / 3 + d ≤ n / 2) :
    deficit n (n / 3 + d) = deficit n (n / 3) / (2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hk : 0 < n / 3 + d + 1 := by omega
    have hl := two_le_quotient hk (by omega : n / 3 + d + 1 ≤ n / 2)
    have hu := (Nat.div_lt_iff_lt_mul hk).mpr (by omega : n < 3 * (n / 3 + d + 1))
    have hq : n / (n / 3 + d + 1) = 2 := by omega
    rw [Nat.add_succ, deficit_step (by omega) (by omega), hq, Nat.cast_ofNat, pow_succ,
      ih (by omega)]
    ring

private theorem prefix_plateau (n m : ℕ) (hl : n / 2 ≤ m) (hu : m ≤ n) :
    prefixValue n m = prefixValue n (n / 2) := by
  induction m, hl using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hq := Nat.div_pos hu (by omega : 0 < m + 1)
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mpr
      (by omega : n < 2 * (m + 1))
    rw [prefix_succ, show n / (m + 1) = 1 by omega, Nat.cast_one, mul_one, ih (by omega)]

private theorem sharp (n : ℕ) :
    0 < ((n - n / 2 + 2 : ℕ) : ℝ) - (a n : ℝ) / prefixValue n n ∧
      ((n - n / 2 + 2 : ℕ) : ℝ) - (a n : ℝ) / prefixValue n n ≤
        1 / (2 : ℝ) ^ (n / 2 - n / 3) := by
  let h := n / 2
  let g := n / 3
  change 0 < ((n - h + 2 : ℕ) : ℝ) - (a n : ℝ) / _ ∧
    ((n - h + 2 : ℕ) : ℝ) - (a n : ℝ) / _ ≤ 1 / (2 : ℝ) ^ (h - g)
  have hle : h ≤ n := Nat.div_le_self _ _
  have hgh : g ≤ h := by dsimp [g, h]; omega
  have hp := prefix_positive n h hle
  have htail : (∑ m ∈ Ico h (n + 1), prefixValue n m) =
      ((n - h + 1 : ℕ) : ℝ) * prefixValue n h := by
    rw [sum_congr rfl (g := fun _ => prefixValue n h) ?_, sum_const, nsmul_eq_mul,
      Nat.card_Ico, show n + 1 - h = n - h + 1 by omega]
    intro m hm
    obtain ⟨hl, hu⟩ := mem_Ico.mp hm
    exact prefix_plateau n m hl (by omega)
  have hsame : prefixValue n n = prefixValue n h := prefix_plateau n n hle le_rfl
  have hdef : ((n - h + 2 : ℕ) : ℝ) - (a n : ℝ) / prefixValue n n = deficit n h := by
    rw [a_eq_sum, ← sum_range_add_sum_Ico _ (by omega : h ≤ n + 1),
      htail, hsame]
    unfold deficit
    push_cast
    field_simp
    ring
  rw [hdef]
  refine ⟨(deficit_pos_le n h le_rfl).1, ?_⟩
  have hsum : g + (h - g) = h := by omega
  have heq := deficit_two_block n (h - g) (show g + (h - g) ≤ h by omega)
  change deficit n (g + (h - g)) = deficit n g / (2 : ℝ) ^ (h - g) at heq
  rw [hsum] at heq
  rw [heq]
  exact div_le_div_of_nonneg_right (deficit_pos_le n g hgh).2 (by positivity)

private theorem asymptotic :
    (fun n : ℕ => (a n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ) / 2 * prefixValue n n) := by
  have hnz : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 * prefixValue n n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ne_of_gt (mul_pos (div_pos hn0 (by norm_num)) (prefix_positive n n le_rfl))
  refine (Asymptotics.isEquivalent_iff_tendsto_one hnz).mpr ?_
  have hu : Tendsto (fun n : ℕ => 1 + 6 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 6
    convert (tendsto_const_nhds (x := (1 : ℝ))).add ht using 1
    · funext n
      ring
    · simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : 0 < (n : ℝ) / 2 := by positivity
    have hb := sharp n
    have hh : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact_mod_cast Nat.div_mul_le_self n 2
    have hh' : (n : ℝ) / 2 ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact_mod_cast (show n ≤ (n / 2 + 1) * 2 by omega)
    have he : 1 / (2 : ℝ) ^ (n / 2 - n / 3) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n / 2 - n / 3)
    have hle : n / 2 ≤ n := Nat.div_le_self _ _
    push_cast [Nat.cast_sub hle] at hb
    rw [Pi.div_apply, mul_comm, ← div_div]
  · apply (le_div_iff₀ hdiv).mpr
    linarith [hb.2.trans he]
  · apply (div_le_iff₀ hdiv).mpr
    rw [show (1 + 6 / (n : ℝ)) * ((n : ℝ) / 2) = (n : ℝ) / 2 + 3 by
      field_simp
      ring]
    linarith [hb.1]

private theorem le_exp (n : ℕ) : (a n : ℝ) ≤ Real.exp (n : ℝ) := by
  have hseries := NormedSpace.expSeries_div_hasSum_exp (n : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at hseries
  rw [a_eq_sum, ← hseries.tsum_eq]
  calc
    _ ≤ ∑ m ∈ range (n + 1), (n : ℝ) ^ m / (m.factorial : ℝ) := by
      apply sum_le_sum
      intro m hm
      rw [prefixValue, prefixProduct, Fin.prod_univ_eq_prod_range (fun k => n / (k + 1)) m,
        Nat.cast_prod]
      have hb (k : ℕ) : ((n / (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (k + 1 : ℕ) := by
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast Nat.div_mul_le_self n (k + 1)
      calc
        _ ≤ ∏ k ∈ range m, (n : ℝ) / (k + 1 : ℕ) :=
          prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => hb k)
        _ = _ := by
          rw [prod_div_distrib, prod_const, card_range, ← Nat.cast_prod,
            ← Nat.factorial_eq_prod_range_add_one]
    _ ≤ ∑' m : ℕ, (n : ℝ) ^ m / (m.factorial : ℝ) :=
      hseries.summable.sum_le_tsum _ (fun _ _ => by positivity)

private theorem root_limit :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp C)) := by
  have ⟨L, hL, hsum, hlimit⟩ := result
  have hCL : C = Real.log L := source_hasSum.unique hsum
  rw [hCL, Real.exp_log hL, ← tendsto_add_atTop_iff_nat 1]
  simpa only [Nat.cast_add, Nat.cast_one] using hlimit

private theorem normalized :
    Tendsto (fun n : ℕ => ((a n : ℝ) / Real.exp (n : ℝ)) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp (C - 1))) := by
  rw [Real.exp_sub]
  apply (root_limit.div_const (Real.exp 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.div_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    mul_one_div_cancel hpos.ne']

private theorem inc_div_le_kernel (j : ℕ) :
    inc j / ((j : ℝ) + 2) ≤ 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right (inc_bounds j).2 (by positivity)

private theorem constant_lt_one : C < 1 := by
  have hv := A400361PillaiMean.hasSum_kernel_one
  have h0 : inc 0 / 2 < 1 / ((1 : ℝ) * 2) := by
    have hlog := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
    norm_num [inc] at *
    linarith
  rw [← hv.tsum_eq]
  exact Summable.tsum_lt_tsum inc_div_le_kernel (i := 0) (by simpa using h0)
    summable_inc hv.summable

/-- The strict plateau deficit, the equivalent of the prefixValue sum, and its exponential bounds. -/
theorem plateauAndExponential :
    (∀ n : ℕ,
      let P := ((∏ k ∈ Icc 1 n, n / k : ℕ) : ℝ)
      0 < ((n - n / 2 + 2 : ℕ) : ℝ) - (a n : ℝ) / P ∧
        ((n - n / 2 + 2 : ℕ) : ℝ) - (a n : ℝ) / P ≤
          1 / (2 : ℝ) ^ (n / 2 - n / 3)) ∧
    (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) / 2 * ((∏ k ∈ Icc 1 n, n / k : ℕ) : ℝ)) ∧
    (∀ n : ℕ, (a n : ℝ) ≤ Real.exp (n : ℝ)) ∧
    Tendsto (fun n : ℕ => ((a n : ℝ) / Real.exp (n : ℝ)) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp ((∑' j, logSummand j) - 1))) ∧
    Real.exp ((∑' j, logSummand j) - 1) < 1 := by
  refine ⟨?_, ?_, le_exp, ?_, ?_⟩
  · intro n
    simpa only [prefixValue, prefix_correspondence] using sharp n
  · simpa only [prefixValue, prefix_correspondence] using asymptotic
  · simpa only [source_hasSum.tsum_eq] using normalized
  · rw [source_hasSum.tsum_eq, Real.exp_lt_one_iff]
    exact sub_neg.mpr constant_lt_one


private theorem log_product_range (n : ℕ) :
    Real.log (prefixValue n n) = ∑ j ∈ range (n - 1), ((n / (j + 2) : ℕ) : ℝ) * inc j := by
  rw [log_product, ← sum_range_add_sum_Ico _ (by omega : n - 1 ≤ n)]
  have hz : (∑ j ∈ Ico (n - 1) n, ((n / (j + 2) : ℕ) : ℝ) * inc j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hh := (mem_Ico.mp hj).1
    simp [Nat.div_eq_of_lt (by omega : n < j + 2)]
  rw [hz, add_zero]

private theorem log_product_bounds (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * C - Real.log (n : ℝ) - 1 ≤ Real.log (prefixValue n n) ∧
    Real.log (prefixValue n n) ≤ (n : ℝ) * C := by
  let u : ℕ → ℝ := fun j => inc j / ((j : ℝ) + 2)
  let v : ℕ → ℝ := fun j => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))
  let N := n - 1
  have hus : Summable (fun j => u (j + N)) :=
    (summable_nat_add_iff N).2 summable_inc
  have hvs : HasSum (fun j => v (j + N)) (1 - ∑ j ∈ range N, v j) :=
    (hasSum_nat_add_iff' N).2 A400361PillaiMean.hasSum_kernel_one
  have hN : (N : ℝ) + 1 = (n : ℝ) := by
    dsimp [N]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have htail : 0 ≤ ∑' j, u (j + N) := by
    apply tsum_nonneg
    intro j
    exact div_nonneg (inc_bounds _).1 (by positivity)
  have htail' : (∑' j, u (j + N)) ≤ 1 / (n : ℝ) := by
    calc
      _ ≤ ∑' j, v (j + N) :=
        hus.tsum_le_tsum (fun j => inc_div_le_kernel (j + N)) hvs.summable
      _ = _ := by
        rw [hvs.tsum_eq]
        change 1 - (∑ j ∈ range N, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) = _
        rw [A400361PillaiMean.kernel_one_prefix, hN]
        ring
  have hsplit : (∑ j ∈ range N, u j) + ∑' j, u (j + N) = C :=
    summable_inc.sum_add_tsum_nat_add N
  have hfloor (j : ℕ) :
      ((n / (j + 2) : ℕ) : ℝ) ≤ (n : ℝ) / ((j : ℝ) + 2) ∧
      (n : ℝ) / ((j : ℝ) + 2) ≤ ((n / (j + 2) : ℕ) : ℝ) + 1 := by
    have h := Nat.floor_div_eq_div (K := ℝ) n (j + 2)
    push_cast at h
    rw [← h]
    exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  have hfinite :
      0 ≤ (n : ℝ) * (∑ j ∈ range N, u j) - Real.log (prefixValue n n) ∧
      (n : ℝ) * (∑ j ∈ range N, u j) - Real.log (prefixValue n n) ≤ Real.log (n : ℝ) := by
    rw [log_product_range, mul_sum, ← sum_sub_distrib]
    rw [show Real.log (n : ℝ) = (∑ j ∈ range N, inc j) by rw [sum_inc, hN]]
    constructor
    · apply sum_nonneg
      intro j hj
      dsimp [u]
      rw [show (n : ℝ) * (inc j / ((j : ℝ) + 2)) =
        ((n : ℝ) / ((j : ℝ) + 2)) * inc j by ring]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hfloor j).1 (inc_bounds j).1)
    · apply sum_le_sum
      intro j hj
      dsimp [u]
      rw [show (n : ℝ) * (inc j / ((j : ℝ) + 2)) =
        ((n : ℝ) / ((j : ℝ) + 2)) * inc j by ring, sub_le_iff_le_add]
      simpa only [add_mul, one_mul, add_comm] using
        mul_le_mul_of_nonneg_right (hfloor j).2 (inc_bounds j).1
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have htail'' : (n : ℝ) * (∑' j, u (j + N)) ≤ 1 := by
    convert mul_le_mul_of_nonneg_left htail' hnR.le using 1
    exact (mul_one_div_cancel hnR.ne').symm
  rw [← hsplit, mul_add]
  constructor
  · linarith [hfinite.2]
  · linarith [hfinite.1, mul_nonneg hnR.le htail]

/-- Exact threshold expansion and pointwise logarithmic bounds at every positive index. -/
theorem logarithmicBounds (n : ℕ) (hn : 0 < n) :
    let P := ((∏ k ∈ Icc 1 n, ⌊(n : ℝ) / (k : ℝ)⌋₊ : ℕ) : ℝ)
    let c := ∑' j, logSummand j
    Real.log P = (∑ j ∈ Icc 2 n,
      Real.log ((j : ℝ) / ((j : ℝ) - 1)) * (⌊(n : ℝ) / (j : ℝ)⌋₊ : ℝ)) ∧
    (n : ℝ) * c - Real.log (n : ℝ) - 1 ≤ Real.log P ∧
    Real.log P ≤ (n : ℝ) * c ∧
    (n : ℝ) * c - Real.log (n : ℝ) - 1 ≤ Real.log (a n : ℝ) ∧
    Real.log (a n : ℝ) ≤ (n : ℝ) * c + Real.log ((n : ℝ) + 1) := by
  simp only [Nat.floor_div_eq_div, source_hasSum.tsum_eq, ← prefix_correspondence]
  obtain ⟨hl, hu⟩ := log_product_bounds n hn
  have hp := prefix_positive n n le_rfl
  have hlo : prefixValue n n ≤ (a n : ℝ) := by exact_mod_cast (sandwich n hn).1
  have hup : (a n : ℝ) ≤ ((n : ℝ) + 1) * prefixValue n n := by
    exact_mod_cast (sandwich n hn).2
  refine ⟨?_, hl, hu, hl.trans (Real.log_le_log hp hlo), ?_⟩
  · rw [log_product_range, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
      show n + 1 - 2 = n - 1 by omega]
    apply sum_congr rfl
    intro j hj
    have hden : (((j + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
      have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      push_cast
      linarith
    rw [add_comm 2 j, mul_comm, Real.log_div (by positivity) hden]
    simp only [inc, Nat.cast_add, Nat.cast_ofNat, add_sub_assoc, show (2 : ℝ) - 1 = 1 by norm_num]
  · have h := Real.log_le_log (hp.trans_le hlo) hup
    rw [Real.log_mul (by positivity) hp.ne'] at h
    linarith

/-- The A208060 name at weight 2, with the same geometric weighting at any real base. -/
noncomputable def weightedSum (t : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range (n + 1), t ^ m * ((∏ k ∈ Icc 1 m, n / k : ℕ) : ℝ)

/-- The A208060 printed formula, which places the factor 2^k inside the product. -/
noncomputable def printedSum (n : ℕ) : ℝ :=
  ∑ m ∈ range (n + 1), ∏ k ∈ Icc 1 m, (2 : ℝ) ^ k * (n / k : ℕ)

private theorem weighted_bounds (t : ℝ) (ht : 1 ≤ t) (n : ℕ) (hn : 0 < n) :
    t ^ n * (a n : ℝ) / ((n : ℝ) + 1) ≤ weightedSum t n ∧
      weightedSum t n ≤ t ^ n * (a n : ℝ) := by
  unfold weightedSum
  simp_rw [← prefix_correspondence]
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hA : (a n : ℝ) ≤ ((n : ℝ) + 1) * prefixValue n n := by
    exact_mod_cast (sandwich n hn).2
  constructor
  · calc
      _ ≤ t ^ n * prefixValue n n := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2
          (by simpa only [mul_comm] using hA)) (pow_nonneg ht0 _)
      _ ≤ ∑ m ∈ range (n + 1), t ^ m * prefixValue n m :=
        single_le_sum (f := fun m => t ^ m * prefixValue n m)
          (fun _ _ => mul_nonneg (pow_nonneg ht0 _) (by positivity))
          (mem_range.mpr (Nat.lt_succ_self n))
  · rw [a_eq_sum, mul_sum]
    exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (mem_range.mp hm))) (by positivity)

private theorem weighted_limit (t : ℝ) (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ => weightedSum t n ^ (1 / (n : ℝ)))
      atTop (𝓝 (t * Real.exp C)) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hplus : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add 1 1 (-1) one_ne_zero.symm).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    convert h using 1
    funext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_mul]
    ring_nf
  have hu := root_limit.const_mul t
  have hl := hu.div hplus one_ne_zero
  rw [div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw : 0 ≤ weightedSum t n := by
      unfold weightedSum
      exact sum_nonneg fun m _ => mul_nonneg (pow_nonneg ht0 _) (by positivity)
    have hroot : (t ^ n) ^ (1 / (n : ℝ)) = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0, mul_one_div_cancel hnR.ne',
        Real.rpow_one]
    have hmul : (t ^ n * (a n : ℝ)) ^ (1 / (n : ℝ)) =
        t * (a n : ℝ) ^ (1 / (n : ℝ)) := by
      rw [Real.mul_rpow (pow_nonneg ht0 _) (by positivity), hroot]
  · rw [Pi.div_apply, ← hmul, ← Real.div_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (weighted_bounds t ht n (by omega)).1 (by positivity)
  · rw [← hmul]
    exact Real.rpow_le_rpow hw (weighted_bounds t ht n (by omega)).2 (by positivity)

private theorem triangular_sum (m : ℕ) :
    (∑ k ∈ Icc 1 m, k) = m * (m + 1) / 2 := by
  rw [← Ico_add_one_right_eq_Icc]
  have h := sum_range_add_sum_Ico (fun k : ℕ => k) (by omega : 1 ≤ m + 1)
  simpa [Finset.sum_range_id, Nat.mul_comm] using h

private theorem printed_eq_triangular (n : ℕ) :
    printedSum n = ∑ m ∈ range (n + 1), (2 : ℝ) ^ (m * (m + 1) / 2) *
      ((∏ k ∈ Icc 1 m, n / k : ℕ) : ℝ) := by
  unfold printedSum
  apply sum_congr rfl
  intro m hm
  rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum, triangular_sum, Nat.cast_prod]

private theorem printed_diverges :
    Tendsto (fun n : ℕ => printedSum n ^ (1 / (n : ℝ))) atTop atTop := by
  have hindex : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 2) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
    exact h.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hindex)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 1 ≤ prefixValue n n := by
    exact_mod_cast prefix_pos n n le_rfl
  have hterm : (2 : ℝ) ^ (n * (n + 1) / 2) ≤ printedSum n := by
    rw [printed_eq_triangular]
    calc
      _ ≤ (2 : ℝ) ^ (n * (n + 1) / 2) * prefixValue n n :=
        le_mul_of_one_le_right (by positivity) hp
      _ ≤ _ := by
        simp only [prefixValue, prefix_correspondence]
        exact single_le_sum
          (f := fun m => (2 : ℝ) ^ (m * (m + 1) / 2) * ((∏ k ∈ Icc 1 m, n / k : ℕ) : ℝ))
          (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self n))
  have htri : (((n * (n + 1) / 2 : ℕ) : ℝ) * (1 / (n : ℝ))) = ((n : ℝ) + 1) / 2 := by
    have hnat := Finset.sum_range_id_mul_two (n + 1)
    rw [Finset.sum_range_id] at hnat
    have hnat' : (n * (n + 1) / 2) * 2 = n * (n + 1) := by
      simpa [Nat.mul_comm] using hnat
    have hreal : ((n * (n + 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast hnat'
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    calc
      _ = (((n * (n + 1) / 2 : ℕ) : ℝ) * 2) * (1 / (n : ℝ)) := by ring
      _ = (n : ℝ) + 1 := by rw [hreal]; field_simp
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ (n * (n + 1) / 2))
    hterm (by positivity : 0 ≤ 1 / (n : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), htri] at hr

/-- The name gives a finite root limit, while the printed formula has unbounded roots. -/
theorem weightedRootLimits :
    (∀ t : ℝ, 1 ≤ t → Tendsto (fun n : ℕ => weightedSum t n ^ (1 / (n : ℝ)))
      atTop (𝓝 (t * Real.exp (∑' j, logSummand j)))) ∧
    (∀ n : ℕ, printedSum n = ∑ m ∈ range (n + 1), (2 : ℝ) ^ (m * (m + 1) / 2) *
      ((∏ k ∈ Icc 1 m, n / k : ℕ) : ℝ)) ∧
    Tendsto (fun n : ℕ => printedSum n ^ (1 / (n : ℝ))) atTop atTop := by
  rw [source_hasSum.tsum_eq]
  exact ⟨weighted_limit, printed_eq_triangular, printed_diverges⟩


#print axioms plateauAndExponential
#print axioms logarithmicBounds
#print axioms weightedRootLimits

end D5.S3.ArithSums.HannaFloorPrefixEstimates
