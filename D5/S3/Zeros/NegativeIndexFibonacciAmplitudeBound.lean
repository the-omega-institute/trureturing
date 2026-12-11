/- GID: D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound
   generality: I
   mirror-B: D5/B/S3/Zeros/NegativeIndexFibonacciAmplitudeBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Mane's negative-index root amplitude is bounded by the floor of the absolute index divided by k. -/

/- Source: S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials,
     arXiv:2507.11596v5, §6, Conjecture 6.6 (upper-bound clause).
     https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6
   Preregistration: https://github.com/the-omega-institute/trureturing/issues/43471
   conjecture_6_6_upper_bound:
   proof_shape: content
   escape_witness: root_norm_pow_le uses both reciprocal disk exclusions,
     normalized_ne_zero_of_norm_lt and one_add_zero_remainder_sum_ne_zero.
   admission_basis: open-problem-resolution (#43471; Proved)
   Direct frozen dependencies:
     D5/S3/Zeros/NegativeIndexFibonacciFactorization.a_at_k
       statement_id: sha256:b98d94bacf0c0986e9e7624f7fa5b79dcdad6edaaa907ec7ca173b199ead3865
     D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.a
       statement_id: sha256:707a746ffc71d0322be55a448cd0ae6f8377a188517e46b39e67254c7c1c8bb8
     D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.F
       statement_id: sha256:5eb2e2fbbe5f3cc992db084d263b52ee2570682c7751977fdc2376e0b8e00dff
     D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.zeta
       statement_id: sha256:e8ea317bfbf6f4fbf93d99e29bb4157358b60b1eb80e2e09401643dfeff6a24a
   amplitude: proof_shape: not-applicable (definition); consumer: conjecture_6_6_upper_bound.
   index_quotient_eq: proof_shape: bind-only; consumer: root_norm_pow_le.
   norm_pow_le_of_reciprocal_exclusion: proof_shape: bind-only; consumer: root_norm_pow_le.
   root_norm_pow_le: proof_shape: content; consumer: conjecture_6_6_upper_bound.
-/

import D5.S3.Zeros.NegativeIndexFibonacciFactorization
import D5.S3.Zeros.NegativeIndexFibonacciReciprocal
import D5.S3.Zeros.NegativeIndexFibonacciReciprocalDisks
import D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation

set_option autoImplicit false

namespace D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound

open Polynomial
open D5.S3.Zeros.NegativeIndexFibonacciReciprocal
open D5.S3.Zeros.NegativeIndexFibonacciReciprocalDisks
  (activeTail scaledTerm normalized normalized_ne_zero_of_norm_lt one_add_zero_remainder_sum_ne_zero)
open D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation (a F zeta)

/-- Mane v5, §6. The zero polynomial has amplitude zero. For a nonzero polynomial,
take the supremum of the amplitudes of its nonzero complex roots. The empty
supremum in `ℝ` is zero. -/
noncomputable def amplitude (k : ℕ) (p : Polynomial ℤ) : ℝ := by
  classical
  exact if p = 0 then 0 else zeta k p

/-- The source floor uses one less than the recurrence coefficient index. -/
private theorem index_quotient_eq {m k h r : ℕ} (hk : 0 < k) (hh : 0 < h)
    (hrk : r < k) (hm : m + 1 = h * k + r) :
    m / k = if r = 0 then h - 1 else h := by
  by_cases hr : r = 0
  · rw [ite_eq_left hr]
    have hmul : h * k = (h - 1) * k + k := by
      calc
        h * k = (h - 1 + 1) * k :=
          congrArg (fun d : ℕ => d * k) (Nat.sub_add_cancel hh).symm
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    have hm' : m = (k - 1) + (h - 1) * k := by omega
    rw [hm', Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (show k - 1 < k by omega),
      Nat.zero_add]
  · rw [ite_eq_right hr]
    have hm' : m = (r - 1) + h * k := by omega
    rw [hm', Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (show r - 1 < k by omega),
      Nat.zero_add]

private theorem norm_pow_le_of_reciprocal_exclusion {k limit : ℕ} {x : ℂ} (hlimit : 0 < limit)
    (hexclude : ¬ ‖(-1 : ℂ) / x ^ k‖ < 1 / (limit : ℝ)) : ‖x‖ ^ k ≤ (limit : ℝ) := by
  apply le_of_not_gt
  intro hlt
  apply hexclude
  rw [norm_div, norm_neg, norm_one, norm_pow]
  exact one_div_lt_one_div_of_lt (by exact_mod_cast hlimit) hlt

/-- The upper bound holds at every complex root of a nonzero negative-index polynomial. -/
private theorem root_norm_pow_le {k : ℕ} {n : ℤ} (hk : 3 ≤ k) (hn : n < 0) {x : ℂ}
    (hp : F k n ≠ 0) (hroot : ((F k n).map (Int.castRingHom ℂ)).eval x = 0) :
    ‖x‖ ^ k ≤ ((n.natAbs / k : ℕ) : ℝ) := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_pow (show k ≠ 0 by omega)]
    exact Nat.cast_nonneg _
  have hk₂ : 2 ≤ k := by omega
  have hkpos : 0 < k := by omega
  let m := (1 - n).toNat
  let h := m / k
  let r := m % k
  have hrk : r < k := Nat.mod_lt m hkpos
  have hm : h * k + r = m := Nat.div_add_mod' m k
  change a k m ≠ 0 at hp
  change ((a k m).map (Int.castRingHom ℂ)).eval x = 0 at hroot
  rw [← hm] at hp hroot
  by_cases hhr : h < r
  · exact (hp (a_eq_zero_of_quotient_lt_remainder hk₂ hrk hhr)).elim
  by_cases heq : h = r
  · have hmono : a k (h * k + r) = (-(X : Polynomial ℤ)) ^ r := by
      simpa only [heq] using a_eq_neg_X_pow_on_diagonal hk₂ hrk
    rw [hmono, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_X] at hroot
    exact (pow_ne_zero r (neg_ne_zero.mpr hx) hroot).elim
  have hrh : r < h := by omega
  have hh : 0 < h := Nat.zero_lt_of_lt hrh
  by_cases hone : h = 1 ∧ r = 0
  · rw [hone.1, hone.2, one_mul, Nat.add_zero, NegativeIndexFibonacciFactorization.a_at_k k hk₂,
      Polynomial.map_one, Polynomial.eval_one] at hroot
    exact (one_ne_zero hroot).elim
  let limit := if r = 0 then h - 1 else h
  have hm_abs : m = n.natAbs + 1 := by
    have habs := Int.ofNat_natAbs_of_nonpos hn.le
    have hindex : 1 - n = ((n.natAbs + 1 : ℕ) : ℤ) := by omega
    change (1 - n).toNat = n.natAbs + 1
    rw [hindex, Int.toNat_natCast]
  have hindex : n.natAbs / k = limit :=
    index_quotient_eq hkpos hh hrk (hm_abs.symm.trans hm.symm)
  have hlimit : 0 < limit := by
    dsimp only [limit]
    split_ifs <;> omega
  rw [hindex]
  by_cases ht : x ^ k = -1
  · rw [← norm_pow, ht, norm_neg, norm_one]
    exact_mod_cast (show 1 ≤ limit by omega)
  apply norm_pow_le_of_reciprocal_exclusion hlimit
  intro hz
  by_cases hr : r = 0
  · have hz₀ : ‖(-1 : ℂ) / x ^ k‖ < 1 / ((h - 1 : ℕ) : ℝ) := by
      simpa only [limit, ite_eq_left hr] using hz
    have hactive : ∀ i ∈ (activeIndices k h 0).erase 0, 1 ≤ i ∧ k * i ≤ h - i := by
      intro i hi
      obtain ⟨hi₀, hi'⟩ := Finset.mem_erase.mp hi
      refine ⟨Nat.pos_of_ne_zero hi₀, ?_⟩
      change i ∈ (Finset.range h).filter (fun j => 0 + k * j ≤ h - j) at hi'
      simpa only [Nat.zero_add] using (Finset.mem_filter.mp hi').2
    rw [hr, Nat.add_zero] at hroot
    exact one_add_zero_remainder_sum_ne_zero hk _ hactive hz₀.le
      ((eval_map_eq_zero_iff_zeroRemainder_eq_zero hk₂ hh hx ht).mp hroot)
  · have hzPositive : ‖(-1 : ℂ) / x ^ k‖ < 1 / (h : ℝ) := by
      simpa only [limit, ite_eq_right hr] using hz
    have htail : activeTail k h r = (activeIndices k h r).erase 0 := by
      ext i
      simp only [activeTail, activeIndices, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      omega
    have hnormalized :
        reciprocalSum k h r ((-1 : ℂ) / x ^ k) = normalized k h r ((-1 : ℂ) / x ^ k) := by
      rw [reciprocalSum_eq_affine_add_tail hh hrh.le, normalized, htail]
      simp only [reciprocalTerm, scaledTerm, Complex.ofReal_div, Complex.ofReal_natCast]
    have hzero := (eval_map_eq_zero_iff_reciprocalSum_eq_zero hk₂ hrk hrh hx ht).mp hroot
    rw [hnormalized] at hzero
    exact normalized_ne_zero_of_norm_lt hk (Nat.pos_of_ne_zero hr) hrh hzPositive hzero

/-- The upper-bound clause of Mane v5, Conjecture 6.6. -/
theorem conjecture_6_6_upper_bound {k : ℕ} {n : ℤ} (hk : 3 ≤ k) (hn : n < 0) :
    amplitude k (F k n) ≤ ((n.natAbs / k : ℕ) : ℝ) := by
  classical
  unfold amplitude
  split_ifs with hp
  · exact Nat.cast_nonneg _
  · let values : Set ℝ := (fun x : ℂ => ‖x‖ ^ k) ''
      {x : ℂ | x ≠ 0 ∧ ((F k n).map (Int.castRingHom ℂ)).eval x = 0}
    change sSup values ≤ _
    by_cases hvalues : values.Nonempty
    · apply csSup_le hvalues
      intro y hy
      obtain ⟨x, ⟨_, he⟩, rfl⟩ := hy
      exact root_norm_pow_le hk hn hp he
    · rw [Set.not_nonempty_iff_eq_empty.mp hvalues, Real.sSup_empty]
      exact Nat.cast_nonneg _

end D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound
