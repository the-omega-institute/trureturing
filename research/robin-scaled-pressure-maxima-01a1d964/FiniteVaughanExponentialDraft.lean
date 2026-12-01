import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

/-! The finite Vaughan identity for a common cutoff and its weighted hyperbola sums. -/

set_option autoImplicit false

noncomputable section

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

namespace FiniteVaughanExponentialDraft

private def truncate (z : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ z then f n else 0, by simp⟩

private theorem truncate_apply (z : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    truncate z f n = if n ≤ z then f n else 0 :=
  rfl

/-- The real-valued Möbius function cut off at `z`, including the endpoint. -/
def shortMoebius (z : ℕ) : ArithmeticFunction ℝ :=
  truncate z (moebius : ArithmeticFunction ℝ)

/-- The von Mangoldt function cut off at `z`, including the endpoint. -/
def shortMangoldt (z : ℕ) : ArithmeticFunction ℝ :=
  truncate z vonMangoldt

/-- The complete convolution identity, with its remainder still present. -/
theorem vonMangoldt_vaughan (z : ℕ) :
    vonMangoldt =
      shortMangoldt z + shortMoebius z * ArithmeticFunction.log -
        shortMoebius z * shortMangoldt z * (ζ : ArithmeticFunction ℝ) +
        (1 - shortMoebius z * (ζ : ArithmeticFunction ℝ)) * (vonMangoldt - shortMangoldt z) := by
  rw [← vonMangoldt_mul_zeta]
  ring

private theorem moebiusRemainder_eq_zero (z d : ℕ) (hd : d ≤ z) :
    (1 - shortMoebius z * (ζ : ArithmeticFunction ℝ)) d = 0 := by
  have hconv :
      (shortMoebius z * (ζ : ArithmeticFunction ℝ)) d =
        ((moebius : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) d := by
    simp only [coe_mul_zeta_apply]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hmd, hd₀⟩ := Nat.mem_divisors.mp hm
    have hmz := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd₀) hmd).trans hd
    rw [shortMoebius, truncate_apply, if_pos hmz]
  change (1 : ArithmeticFunction ℝ) d - (shortMoebius z * (ζ : ArithmeticFunction ℝ)) d = 0
  rw [hconv, coe_moebius_mul_coe_zeta, sub_self]

/-- Both factors of the remainder vanish at every index at most `z`. -/
private theorem vaughanRemainder_eq_zero (z n : ℕ) (hn : n < (z + 1) ^ 2) :
    ((1 - shortMoebius z * (ζ : ArithmeticFunction ℝ)) * (vonMangoldt - shortMangoldt z)) n =
      0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases hd : p.1 ≤ z
  · rw [moebiusRemainder_eq_zero z p.1 hd, zero_mul]
  · have hm : p.2 ≤ z := by
      by_contra hm
      have hlow := Nat.mul_le_mul (Nat.succ_le_of_lt (lt_of_not_ge hd))
        (Nat.succ_le_of_lt (lt_of_not_ge hm))
      exact (not_le_of_gt hn) (by simpa only [pow_two, hprod] using hlow)
    have hzero : (vonMangoldt - shortMangoldt z) p.2 = 0 := by
      change vonMangoldt p.2 - shortMangoldt z p.2 = 0
      rw [shortMangoldt, truncate_apply, if_pos hm, sub_self]
    rw [hzero, mul_zero]

/-- Below the first possible index of the remainder, the three short terms are exact. -/
theorem vonMangoldt_eq_truncated_vaughan (z n : ℕ) (hn : n < (z + 1) ^ 2) :
    vonMangoldt n =
      (shortMangoldt z + shortMoebius z * ArithmeticFunction.log -
        shortMoebius z * shortMangoldt z * (ζ : ArithmeticFunction ℝ)) n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (vonMangoldt_vaughan z)
  simpa only [ArithmeticFunction.add_apply, vaughanRemainder_eq_zero z n hn, add_zero] using h

/-- Reorder the divisor antidiagonals with the weight kept at the product index. -/
private theorem sum_weighted_mul (f g : ArithmeticFunction ℝ) (w : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (f * g) n * w n) =
      ∑ d ∈ Ioc 0 N, f d * ∑ k ∈ Ioc 0 (N / d), g k * w (d * k) := by
  have hgrid :
      (∑ n ∈ Ioc 0 N, (f * g) n * w n) =
        ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun p => p.1 * p.2 ≤ N),
          f p.1 * g p.2 * w (p.1 * p.2) := by
    calc
      _ = ∑ n ∈ Ioc 0 N,
          ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun p => p.1 * p.2 = n),
            f p.1 * g p.2 * w (p.1 * p.2) := by
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨hn₀, hnN⟩ := mem_Ioc.mp hn
        rw [ArithmeticFunction.mul_apply, sum_mul,
          Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn₀.ne' hnN]
        exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      _ = _ := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
        have hpos := Nat.mul_pos (mem_Ioc.mp hp₁).1 (mem_Ioc.mp hp₂).1
        simp [hpos]
  rw [hgrid, sum_filter, sum_product]
  refine sum_congr rfl fun d hd => ?_
  have hd₀ := (mem_Ioc.mp hd).1
  have hfilter : (Ioc 0 N).filter (fun k => d * k ≤ N) = Ioc 0 (N / d) := by
    ext k
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hk, _⟩, hdk⟩
      exact ⟨hk, (Nat.le_div_iff_mul_le hd₀).2 (by simpa only [Nat.mul_comm k d] using hdk)⟩
    · rintro ⟨hk, hkd⟩
      exact ⟨⟨hk, hkd.trans (Nat.div_le_self N d)⟩,
        by simpa only [Nat.mul_comm k d] using (Nat.le_div_iff_mul_le hd₀).1 hkd⟩
  rw [← sum_filter, hfilter, Finset.mul_sum]
  exact sum_congr rfl fun k _ => mul_assoc (f d) (g k) (w (d * k))

private theorem sum_truncate_mul_weight (f : ArithmeticFunction ℝ) (w : ℕ → ℝ) (z N : ℕ) :
    (∑ n ∈ Ioc 0 N, truncate z f n * w n) =
      ∑ n ∈ Ioc 0 (min z N), f n * w n := by
  have hfilter : (Ioc 0 N).filter (fun n => n ≤ z) = Ioc 0 (min z N) := by
    ext n
    simp only [mem_filter, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hn, hN⟩, hz⟩ => ⟨hn, hz, hN⟩,
      fun ⟨hn, hz, hN⟩ => ⟨⟨hn, hN⟩, hz⟩⟩
  simp_rw [truncate_apply, ite_mul, zero_mul, ← sum_filter]
  rw [hfilter]

private theorem sum_weighted_truncated_mul (f g : ArithmeticFunction ℝ) (w : ℕ → ℝ)
    (z N : ℕ) :
    (∑ n ∈ Ioc 0 N, (truncate z f * g) n * w n) =
      ∑ d ∈ Ioc 0 z, f d * ∑ k ∈ Ioc 0 (N / d), g k * w (d * k) := by
  rw [sum_weighted_mul,
    sum_truncate_mul_weight f (fun d => ∑ k ∈ Ioc 0 (N / d), g k * w (d * k)) z N]
  apply sum_subset
  · intro d hd
    obtain ⟨hd₀, hdmin⟩ := mem_Ioc.mp hd
    exact mem_Ioc.mpr ⟨hd₀, hdmin.trans (min_le_left z N)⟩
  · intro d hd hdmin
    obtain ⟨hd₀, hdz⟩ := mem_Ioc.mp hd
    have hNd : N < d := lt_of_not_ge fun hdN => hdmin (mem_Ioc.mpr ⟨hd₀, le_min hdz hdN⟩)
    rw [Nat.div_eq_of_lt hNd]
    simp

/-- The weighted prefix is a short Mangoldt sum, a logarithmic sum, and a triple sum
with the Möbius and Mangoldt indices cut off at `z`. -/
theorem sum_weighted_vonMangoldt_eq (z N : ℕ) (hN : N < (z + 1) ^ 2) (w : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N, vonMangoldt n * w n) =
      (∑ m ∈ Ioc 0 (min z N), vonMangoldt m * w m) +
        (∑ d ∈ Ioc 0 z, (moebius d : ℝ) *
          ∑ k ∈ Ioc 0 (N / d), Real.log (k : ℝ) * w (d * k)) -
        (∑ d ∈ Ioc 0 z, (moebius d : ℝ) *
          ∑ m ∈ Ioc 0 z, vonMangoldt m * ∑ k ∈ Ioc 0 (N / (d * m)), w (d * m * k)) := by
  have hshort :
      (∑ n ∈ Ioc 0 N, shortMangoldt z n * w n) =
        ∑ m ∈ Ioc 0 (min z N), vonMangoldt m * w m :=
    sum_truncate_mul_weight vonMangoldt w z N
  have hlog :
      (∑ n ∈ Ioc 0 N, (shortMoebius z * ArithmeticFunction.log) n * w n) =
        ∑ d ∈ Ioc 0 z, (moebius d : ℝ) *
          ∑ k ∈ Ioc 0 (N / d), Real.log (k : ℝ) * w (d * k) := by
    simpa only [shortMoebius, intCoe_apply, ArithmeticFunction.log_apply] using
      sum_weighted_truncated_mul (moebius : ArithmeticFunction ℝ) ArithmeticFunction.log w z N
  have htriple :
      (∑ n ∈ Ioc 0 N, (shortMoebius z * shortMangoldt z * (ζ : ArithmeticFunction ℝ)) n * w n) =
        ∑ d ∈ Ioc 0 z, (moebius d : ℝ) *
          ∑ m ∈ Ioc 0 z, vonMangoldt m * ∑ k ∈ Ioc 0 (N / (d * m)), w (d * m * k) := by
    rw [mul_assoc, shortMoebius,
      sum_weighted_truncated_mul (moebius : ArithmeticFunction ℝ)
        (shortMangoldt z * (ζ : ArithmeticFunction ℝ)) w z N]
    simp only [intCoe_apply]
    refine sum_congr rfl fun d _ => ?_
    apply congrArg (fun x : ℝ => (moebius d : ℝ) * x)
    rw [shortMangoldt,
      sum_weighted_truncated_mul vonMangoldt (ζ : ArithmeticFunction ℝ)
        (fun k => w (d * k)) z (N / d)]
    refine sum_congr rfl fun m _ => ?_
    apply congrArg (fun x : ℝ => vonMangoldt m * x)
    rw [Nat.div_div_eq_div_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk₀ := (mem_Ioc.mp hk).1.ne'
    rw [natCoe_apply, zeta_apply_ne hk₀, Nat.cast_one, one_mul, ← Nat.mul_assoc]
  calc
    _ = ∑ n ∈ Ioc 0 N, (shortMangoldt z n * w n +
          (shortMoebius z * ArithmeticFunction.log) n * w n -
          (shortMoebius z * shortMangoldt z * (ζ : ArithmeticFunction ℝ)) n * w n) := by
      refine sum_congr rfl fun n hn => ?_
      rw [vonMangoldt_eq_truncated_vaughan z n ((mem_Ioc.mp hn).2.trans_lt hN)]
      simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
        add_mul, neg_mul]
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, hshort, hlog, htriple]

/-- At `z = ⌊√N⌋`, the three short terms give the exact exponential Mangoldt prefix. -/
theorem sum_exp_vonMangoldt_eq (N : ℕ) (r : ℝ) :
    let z := Nat.sqrt N
    (∑ n ∈ Ioc 0 N, vonMangoldt n * Real.exp (-(n : ℝ) / r)) =
      (∑ m ∈ Ioc 0 z, vonMangoldt m * Real.exp (-(m : ℝ) / r)) +
        (∑ d ∈ Ioc 0 z, (moebius d : ℝ) *
          ∑ k ∈ Ioc 0 (N / d), Real.log (k : ℝ) * Real.exp (-((d * k : ℕ) : ℝ) / r)) -
        (∑ d ∈ Ioc 0 z, (moebius d : ℝ) *
          ∑ m ∈ Ioc 0 z, vonMangoldt m *
            ∑ k ∈ Ioc 0 (N / (d * m)), Real.exp (-((d * m * k : ℕ) : ℝ) / r)) := by
  have hN : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
  simpa only [min_eq_left (Nat.sqrt_le_self N)] using
    sum_weighted_vonMangoldt_eq (Nat.sqrt N) N hN (fun n => Real.exp (-(n : ℝ) / r))

end FiniteVaughanExponentialDraft
