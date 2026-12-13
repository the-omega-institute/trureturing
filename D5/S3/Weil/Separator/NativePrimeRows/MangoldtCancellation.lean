/- GID: D5/S3/Weil/Separator/NativePrimeRows/MangoldtCancellation
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/NativePrimeRows/MangoldtCancellation
   mirror-E: none(waiver:finite-arithmetic-row-estimate)
   anchors: []
   utility: none
   digest: The omitted root Mangoldt charge pays the complete opposite-arm prime-power row. -/

import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Arithmetic rows of the native integer/reciprocal Weil grid.
The opposite-arm product includes every prime power, including the diagonal.
No hypothesis about zeta zeros or prime asymptotics is used. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation

open Finset
open scoped ArithmeticFunction.vonMangoldt

private theorem product_support {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : Λ (n * m) ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ m = n.minFac ^ k ∧ Λ (n * m) = Λ n := by
  obtain ⟨p, r, hp, hr, hprod⟩ :=
    (isPrimePow_nat_iff (n * m)).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  have hnd : n ∣ p ^ r := by rw [hprod]; exact dvd_mul_right n m
  have hmd : m ∣ p ^ r := by rw [hprod]; exact dvd_mul_left m n
  obtain ⟨a, _ha, hna⟩ := (Nat.dvd_prime_pow hp).mp hnd
  obtain ⟨k, _hk, hmk⟩ := (Nat.dvd_prime_pow hp).mp hmd
  have ha0 : a ≠ 0 := by
    intro ha0
    simp only [ha0, pow_zero] at hna
    omega
  have hk0 : k ≠ 0 := by
    intro hk0
    simp only [hk0, pow_zero] at hmk
    omega
  have hfac : n.minFac = p := by rw [hna, hp.pow_minFac ha0]
  refine ⟨k, Nat.pos_of_ne_zero hk0, ?_, ?_, ?_⟩
  · rw [hmk]
    exact (Nat.lt_pow_self hp.one_lt).le
  · simpa only [hfac] using hmk
  · rw [← hprod, hna, ArithmeticFunction.vonMangoldt_apply_pow hr.ne',
      ArithmeticFunction.vonMangoldt_apply_pow ha0]

private theorem reciprocal_powers_le_one (p N : ℕ) (hp : 2 ≤ p) :
    (∑ k ∈ Icc 1 N, ((p : ℝ) ^ k)⁻¹) ≤ 1 := by
  let q : ℝ := (p : ℝ)⁻¹
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : 0 ≤ q := inv_nonneg.mpr hp0.le
  have hpq : (p : ℝ) * q = 1 := mul_inv_cancel₀ hp0.ne'
  have hq2 : 2 * q ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hp2 hq0
    nlinarith
  have hq1 : q < 1 := by linarith
  have hgeo := geom_sum_Ico_le_of_lt_one (m := 1) (n := N + 1) hq0 hq1
  have heq : Icc 1 N = Ico 1 (N + 1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
  calc
    _ = ∑ k ∈ Ico 1 (N + 1), q ^ k := by
      rw [heq]
      simp only [q, inv_pow]
    _ ≤ q / (1 - q) := by simpa only [pow_one] using hgeo
    _ ≤ 1 := (div_le_one (by linarith : 0 < 1 - q)).mpr (by linarith)

private theorem opposite_arm_le {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    (∑ m ∈ Icc 2 N, Λ (n * m) / (m : ℝ)) ≤ Λ n := by
  classical
  let s := (Icc 2 N).filter (fun m => Λ (n * m) ≠ 0)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hsum :
      (∑ m ∈ Icc 2 N, Λ (n * m) / (m : ℝ)) =
        Λ n * ∑ m ∈ s, (m : ℝ)⁻¹ := by
    dsimp only [s]
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro m hm
    by_cases h : Λ (n * m) = 0
    · simp [h]
    · obtain ⟨_k, _hk0, _hkm, _hmk, hv⟩ := product_support hn (mem_Icc.mp hm).1 h
      rw [if_pos h, hv, div_eq_mul_inv]
  have hsub : s ⊆ (Icc 1 N).image (fun k => p ^ k) := by
    intro m hm
    obtain ⟨hmem, hnonzero⟩ := mem_filter.mp hm
    obtain ⟨k, hk0, hkm, hmk, _hv⟩ := product_support hn (mem_Icc.mp hmem).1 hnonzero
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk0, hkm.trans (mem_Icc.mp hmem).2⟩, hmk.symm⟩
  have hinv :
      (∑ m ∈ s, (m : ℝ)⁻¹) ≤ ∑ k ∈ Icc 1 N, ((p : ℝ) ^ k)⁻¹ := by
    calc
      _ ≤ ∑ m ∈ (Icc 1 N).image (fun k => p ^ k), (m : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by
        rw [sum_image (fun i _hi j _hj hij => Nat.pow_right_injective hp.two_le hij)]
        simp only [Nat.cast_pow]
  calc
    _ = Λ n * ∑ m ∈ s, (m : ℝ)⁻¹ := hsum
    _ ≤ Λ n * ∑ k ∈ Icc 1 N, ((p : ℝ) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Λ n * 1 := mul_le_mul_of_nonneg_left
      (reciprocal_powers_le_one p N hp.two_le) ArithmeticFunction.vonMangoldt_nonneg
    _ = Λ n := mul_one _

/-- The complete opposite-arm row is nonnegative and paid by the omitted root charge.
Together with the proper-divisor row it costs at most log n. -/
theorem opposite_arm_charge (n N : ℕ) (hn : 2 ≤ n) :
    0 ≤ (∑ m ∈ Icc 2 N, Λ (n * m) / (m : ℝ)) ∧
    (∑ m ∈ Icc 2 N, Λ (n * m) / (m : ℝ)) ≤ Λ n ∧
    (∑ d ∈ n.divisors.erase n, Λ d) +
      (∑ m ∈ Icc 2 N, Λ (n * m) / (m : ℝ)) ≤ Real.log n := by
  have hrow := opposite_arm_le hn N
  refine ⟨sum_nonneg (fun m _hm =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg m)), hrow, ?_⟩
  have hid : (∑ d ∈ n.divisors.erase n, Λ d) + Λ n = Real.log n := by
    rw [sum_erase_add _ _ (Nat.mem_divisors_self n (by omega))]
    exact ArithmeticFunction.vonMangoldt_sum
  linarith

#print axioms opposite_arm_charge

end D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation
