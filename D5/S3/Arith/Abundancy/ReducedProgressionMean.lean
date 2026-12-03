/- GID: D5/S3/Arith/Abundancy/ReducedProgressionMean
   generality: G
   mirror-B: D5/B/S3/Arith/Abundancy/ReducedProgressionMean
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: A finite divisor incidence count bounds the mean abundancy in a reduced progression. -/

import D5.S3.Arith.Robin.PrimeFiberPropagation
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Field

namespace D5.S3.Arith.Abundancy.ReducedProgressionMean

open Finset
open D5.S3.Arith.Robin.PrimeFiberPropagation

private lemma ratio_sum (n : ℕ) :
    divisorRatio n = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
  rw [divisorRatio, ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.sum_div]
  rw [← Nat.sum_div_divisors n (fun d => (d : ℝ)⁻¹)]
  apply sum_congr rfl
  intro d hd
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hpos := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div hdiv (by exact_mod_cast hpos.ne')]
  simp [inv_div]

private lemma divisor_hit_card {a b d N : ℕ} (hab : a.Coprime b) (hd : 0 < d) :
    ((range N).filter (fun i => d ∣ a + b * i)).card ≤ N / d + 1 := by
  classical
  by_cases hex : ∃ i ∈ range N, d ∣ a + b * i
  · obtain ⟨j, hj, hdiv⟩ := hex
    have hcop : d.Coprime b := Nat.Coprime.of_dvd_left hdiv ((Nat.coprime_add_mul_left_left a b j).2 hab)
    have hsub : ((range N).filter (fun i => d ∣ a + b * i)) ⊆ ((range N).filter (fun i => i ≡ j [MOD d])) := by
      intro i hi
      obtain ⟨hi, hx⟩ := mem_filter.mp hi
      apply mem_filter.mpr ⟨hi, ?_⟩
      apply Nat.ModEq.cancel_left_of_coprime hcop
      exact Nat.ModEq.rfl.add_left_cancel ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hdiv).symm)
    apply (card_le_card hsub).trans
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd]
    split <;> omega
  · have hzero : (range N).filter (fun i => d ∣ a + b * i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hex ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
    simp [hzero]

/-- Finite divisor-ratio sum along a progression of coprime initial term and step. -/
theorem divisor_ratio_sum_le {a b N Y : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hY : ∀ i < N, a + b * i ≤ Y) :
    ∑ i ∈ range N, divisorRatio (a + b * i) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 Y, ((d : ℝ)⁻¹) ^ 2 + ∑ d ∈ Icc 1 Y, (d : ℝ)⁻¹ := by
  classical
  have hrow (i : ℕ) (hi : i ∈ range N) : (a + b * i).divisors =
      (Icc 1 Y).filter (fun d => d ∣ a + b * i) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    have hp : 0 < a + b * i := by omega
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans (hY i (mem_range.mp hi))⟩, hd⟩
    · exact fun h => ⟨h.2, hp.ne'⟩
  calc
    ∑ i ∈ range N, divisorRatio (a + b * i) =
        ∑ i ∈ range N, ∑ d ∈ Icc 1 Y, if d ∣ a + b * i then (d : ℝ)⁻¹ else 0 := by
          apply sum_congr rfl; intro i hi; rw [ratio_sum, hrow i hi, sum_filter]
    _ = ∑ d ∈ Icc 1 Y, (((range N).filter (fun i => d ∣ a + b * i)).card : ℝ) * (d : ℝ)⁻¹ := by
          rw [sum_comm]; apply sum_congr rfl; intro d hd; rw [← sum_filter]; simp
    _ ≤ ∑ d ∈ Icc 1 Y, ((N : ℝ) / d + 1) * (d : ℝ)⁻¹ := by
          apply sum_le_sum; intro d hd
          have hdpos : 0 < d := (mem_Icc.mp hd).1
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            _ ≤ ((N / d + 1 : ℕ) : ℝ) := by exact_mod_cast divisor_hit_card (N := N) hab hdpos
            _ ≤ _ := by push_cast; gcongr; exact Nat.cast_div_le
    _ = _ := by rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro d hd; ring

/-- A strict cap on the displayed finite mean supplies an actual small term. -/
theorem exists_divisor_ratio_lt_two {a b N Y : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hY : ∀ i < N, a + b * i ≤ Y)
    (hbound : (N : ℝ) * ∑ d ∈ Icc 1 Y, ((d : ℝ)⁻¹) ^ 2 + ∑ d ∈ Icc 1 Y, (d : ℝ)⁻¹ < 2 * N) :
    ∃ i < N, divisorRatio (a + b * i) < 2 := by
  by_contra! h
  have hlow := Finset.sum_le_sum (s := range N) (fun i hi => h i (mem_range.mp hi))
  simp at hlow
  linarith [divisor_ratio_sum_le ha hab hY]

end D5.S3.Arith.Abundancy.ReducedProgressionMean
