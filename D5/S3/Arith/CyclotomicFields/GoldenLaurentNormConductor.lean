/- GID: D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor
   mirror-E: none(waiver:finite-laurent-logarithmic-coefficient-arithmetic)
   anchors: []
   utility: none
   digest: Finite root-of-unity trace of Laurent logarithm coefficients and exact high-depth vanishing. -/

import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.GoldenLaurentNormConductor

def divisorReadout {R : Type*} [Semiring R] (H : ℕ → R) (d i : ℕ) : R :=
  (i : R) * ∑ n ∈ Finset.range d, if i ∣ n then H n else 0

private theorem root_trace {K : Type*} [Field K] {ζ : K} {i : ℕ}
    (hζ : IsPrimitiveRoot ζ i) (n : ℕ) :
    (∑ a ∈ Finset.range i, (ζ ^ n) ^ a) = if i ∣ n then (i : K) else 0 := by
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).2 h]
    simp
  · have hn : ζ ^ n ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd n).1 h')
    have hi : (ζ ^ n) ^ i = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have he := geom_sum_mul (ζ ^ n) i
    rw [hi, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn)

theorem finite_laurent_trace {K : Type*} [Field K] {ζ : K} {i : ℕ}
    (hζ : IsPrimitiveRoot ζ i) (H : ℕ → K) (d : ℕ) :
    (∑ a ∈ Finset.range i, ∑ n ∈ Finset.range d, H n * (ζ ^ n) ^ a) =
      divisorReadout H d i := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, root_trace hζ]
  unfold divisorReadout
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> simp [mul_comm]

private theorem exceptional_index_zero (p s k d : ℕ) (hk : k ≤ s + 1)
    (H : ℕ → ZMod (p ^ k)) :
    divisorReadout H d (p ^ (s+1)) = 0 := by
  unfold divisorReadout
  have hd : p ^ k ∣ p ^ (s+1) := pow_dvd_pow p hk
  obtain ⟨q,hq⟩ := hd
  rw [hq, Nat.cast_mul] <;> simp [ZMod.natCast_self]

private theorem log_coefficient_exponent (p r j : ℕ) (hr : 1 ≤ r) (hj : 1 ≤ j) :
    j - 1 ≤ (j - 1) * (r + 1) - padicValNat p j := by
  have hv := Nat.padicValNat_lt_self (p := p) (show j ≠ 0 by omega)
  have hm : (j - 1) * 2 ≤ (j - 1) * (r+1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private theorem log_coefficient_tail_zero (p r j k : ℕ)
    (hr : 1 ≤ r) (hj : k < j) :
    ((p : ZMod (p ^ k)) ^ ((j - 1) * (r + 1) - padicValNat p j)) = 0 := by
  have h := log_coefficient_exponent p r j hr (by omega)
  have hk : k ≤ (j - 1) * (r+1) - padicValNat p j := by omega
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hk
  have hc : (p : ZMod (p ^ k)) ^ k = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hq, pow_add, hc, zero_mul]

/-- The finite normalized logarithmic coefficient vector, where C j n is
the nth coefficient of the jth Laurent power and u j includes the sign
and inverse of the p-prime part of j. -/
def logCoefficientVector (p r k : ℕ) (C : ℕ → ℕ → ZMod (p ^ k))
    (u : ℕ → ZMod (p ^ k)) (N n : ℕ) : ZMod (p ^ k) :=
  ∑ a ∈ Finset.range N,
    (p : ZMod (p ^ k)) ^ (a * (r + 1) - padicValNat p (a + 1)) *
      u (a + 1) * C (a + 1) n

/-- Every coefficient of the normalized logarithm is unchanged by
discarding log terms strictly beyond order k. -/
theorem finite_log_vector_truncate (p r k : ℕ) (hr : 1 ≤ r)
    (C : ℕ → ℕ → ZMod (p ^ k)) (u : ℕ → ZMod (p ^ k))
    (N : ℕ) (hN : k ≤ N) :
    logCoefficientVector p r k C u N = logCoefficientVector p r k C u k := by
  funext n
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN
  subst N
  clear hN
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ]
    change (∑ a ∈ Finset.range ((k+m)+1),
      (p : ZMod (p ^ k)) ^ (a * (r+1) - padicValNat p (a+1)) *
        u (a+1) * C (a+1) n) = _
    rw [Finset.sum_range_succ]
    have hz := log_coefficient_tail_zero p r (k+m+1) k hr (by omega)
    have hsub : k + m + 1 - 1 = k + m := by omega
    rw [hsub] at hz
    simp only [hz, zero_mul, add_zero]
    exact ih

/-- The same truncation computes all finite divisor readouts at once,
not just the normalized logarithm coefficient vector. -/
theorem finite_log_readout_truncate (p r k : ℕ) (hr : 1 ≤ r)
    (C : ℕ → ℕ → ZMod (p ^ k)) (u : ℕ → ZMod (p ^ k))
    (N : ℕ) (hN : k ≤ N) (d i : ℕ) :
    divisorReadout (logCoefficientVector p r k C u N) d i =
      divisorReadout (logCoefficientVector p r k C u k) d i := by
  rw [finite_log_vector_truncate p r k hr C u N hN]

/-- The exceptional index contributes zero to the truncated finite
conductor readout, for every truncation order at least k. -/
theorem finite_log_exceptional_redundant (p r s k : ℕ) (hr : 1 ≤ r)
    (hk : k ≤ s + 1) (C : ℕ → ℕ → ZMod (p ^ k))
    (u : ℕ → ZMod (p ^ k)) (N : ℕ) (hN : k ≤ N) (d : ℕ) :
    divisorReadout (logCoefficientVector p r k C u N) d (p ^ (s+1)) = 0 := by
  rw [finite_log_readout_truncate p r k hr C u N hN]
  exact exceptional_index_zero p s k d hk _

end D5.S3.Arith.CyclotomicFields.GoldenLaurentNormConductor
