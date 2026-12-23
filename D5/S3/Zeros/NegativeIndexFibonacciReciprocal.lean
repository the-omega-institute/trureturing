/- GID: D5/S3/Zeros/NegativeIndexFibonacciReciprocal
   generality: I
   mirror-B: D5/B/S3/Zeros/NegativeIndexFibonacciReciprocal
   mirror-E: none(waiver:general-polynomial-identity)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Basic, mathlib/module/Mathlib.Data.Nat.Choose.Sum]
   utility: none
   digest: Exact binomial expansion and reciprocal root equations for negative-index k-generalized Fibonacci polynomials. -/

/-
   Source: S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials,
     arXiv:2507.11596v5, §6, Conjecture 6.6 (upper-bound clause).
     https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6
   Preregistration: https://github.com/the-omega-institute/trureturing/issues/43471
   admission_basis: escape-witness
   escape_witness: a_eq_binomial_sums, one_add_mul_eval₂_eq_reciprocalSum
   Direct frozen dependencies:
     D5/S3/Zeros/NegativeIndexFibonacciFactorization.A_trunc
       statement_id: sha256:6c94ca2fa9932ff5e2b25e79a70a88591b21799930403ebd25b4e673822ba246
     D5/S3/Zeros/NegativeIndexFibonacciFactorization.B
       statement_id: sha256:71ad1688e03eaaf511f0102b3145e5597fbbea2055d8554edb1edd1da41fe2eb
     D5/S3/Zeros/NegativeIndexFibonacciFactorization.B_coeff
       statement_id: sha256:788ff343accf5e9e212a5f5a4e33417e0e8d7adedc2b9265b42ad78109057929
     D5/S3/Zeros/NegativeIndexFibonacciFactorization.B_coeff_low
       statement_id: sha256:10af3aba26002662c5b2bfe3ae3468420e7aaf72b833359919a20885d340fe2f
     D5/S3/Zeros/NegativeIndexFibonacciFactorization.P
       statement_id: sha256:02a14ec188ed42d05ad7ed3f9cdf95b9a1769919187b0b4b4ab8db97a636b398
     D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.a
       statement_id: sha256:707a746ffc71d0322be55a448cd0ae6f8377a188517e46b39e67254c7c1c8bb8
   The root equations apply to the recurrence coefficient a k (h * k + r) for
   2 ≤ k and r < k. At the source index n < 0, the coefficient index is 1 - n.
   Utility is none because the identities are symbolic and uniform in the indices.

   binomialTerm: definition; consumers: coeff_P_pow, geometric_coeff, a_eq_binomial_sums,
     eval₂_binomialTerm, a_eq_zero_of_quotient_lt_remainder, a_eq_neg_X_pow_on_diagonal.
   a_eq_coeff_sums: proof_shape: bind-only; consumer: a_eq_binomial_sums.
   coeff_P_pow: proof_shape: content; consumer: geometric_coeff.
   geometric_coeff: proof_shape: content; consumer: a_eq_binomial_sums.
   a_eq_binomial_sums: proof_shape: content; consumers: eval₂_eq_sum_pairedTerm,
     a_eq_zero_of_quotient_lt_remainder, a_eq_neg_X_pow_on_diagonal.
   pairedTerm: definition; consumers: one_add_mul_pairedTerm, eval₂_eq_sum_pairedTerm,
     pairedTerm_normalization.
   one_add_mul_pairedTerm: proof_shape: content; consumer: pairedTerm_normalization.
   activeIndices: definition; consumers: eval₂_eq_sum_pairedTerm, reciprocalSum,
     one_add_mul_eval₂_eq_reciprocalSum, reciprocalSum_eq_affine_add_tail,
     reciprocalSum_zero_eq_mul, eval_map_eq_zero_iff_zeroRemainder_eq_zero,
     NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   eval₂_binomialTerm: proof_shape: bind-only; consumer: eval₂_eq_sum_pairedTerm.
   eval₂_eq_sum_pairedTerm: proof_shape: content;
     consumer: one_add_mul_eval₂_eq_reciprocalSum.
   reciprocalTerm: definition; consumers: reciprocalSum, pairedTerm_normalization,
     reciprocalSum_eq_affine_add_tail, reciprocalSum_zero_eq_mul,
     NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   reciprocalSum: definition; consumers: one_add_mul_eval₂_eq_reciprocalSum,
     eval_map_eq_zero_iff_reciprocalSum_eq_zero, reciprocalSum_eq_affine_add_tail,
     reciprocalSum_zero_eq_mul, NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   pairedTerm_normalization: proof_shape: content; consumer: one_add_mul_eval₂_eq_reciprocalSum.
   one_add_mul_eval₂_eq_reciprocalSum: proof_shape: content;
     consumer: eval_map_eq_zero_iff_reciprocalSum_eq_zero.
   eval_map_eq_zero_iff_reciprocalSum_eq_zero: proof_shape: content; consumers:
     eval_map_eq_zero_iff_zeroRemainder_eq_zero, NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   reciprocalSum_eq_affine_add_tail: proof_shape: bind-only; consumers:
     reciprocalSum_zero_eq_mul, NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   zeroRemainderTerm: definition; consumers: reciprocalSum_zero_eq_mul,
     eval_map_eq_zero_iff_zeroRemainder_eq_zero,
     NegativeIndexFibonacciReciprocalDisks.norm_zero_remainder_sum_le,
     NegativeIndexFibonacciReciprocalDisks.one_add_zero_remainder_sum_ne_zero.
   reciprocalSum_zero_eq_mul: proof_shape: content;
     consumer: eval_map_eq_zero_iff_zeroRemainder_eq_zero.
   eval_map_eq_zero_iff_zeroRemainder_eq_zero: proof_shape: content;
     consumer: NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   a_eq_zero_of_quotient_lt_remainder: proof_shape: content;
     consumer: NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   a_eq_neg_X_pow_on_diagonal: proof_shape: content;
     consumer: NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
-/

import D5.S3.Zeros.NegativeIndexFibonacciFactorization
import D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false

namespace D5.S3.Zeros.NegativeIndexFibonacciReciprocal

open Polynomial
open D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation (a)

section
open D5.S3.Zeros.NegativeIndexFibonacciFactorization (A_trunc B B_coeff B_coeff_low P)

local notation "x" => (X : Polynomial ℤ)

private theorem a_eq_coeff_sums {k L m : ℕ} (hk : 2 ≤ k) (hm : m < k * L) :
    a k m = (∑ n ∈ Finset.range L, PowerSeries.coeff m (B k ^ n)) -
      (if k ≤ m then
        x ^ k * ∑ n ∈ Finset.range L, PowerSeries.coeff (m - k) (B k ^ n)
      else 0) := by
  rw [A_trunc k L m hk hm, sub_mul, one_mul, mul_assoc, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp only [map_sum, mul_zero]

/-- The binomial contribution of degree `d` in the linear polynomial raised to `n`.
It vanishes automatically when `n < d`. -/
private noncomputable def binomialTerm (k n d : ℕ) : Polynomial ℤ :=
  (n.choose d : Polynomial ℤ) * (-x) ^ d * (1 + x ^ k) ^ (n - d)

private theorem coeff_P_pow (k n d : ℕ) :
    ((P k) ^ n).coeff d = binomialTerm k n d := by
  have hP : P k = C (-x) * X + C (1 + x ^ k) := by
    rw [P, map_neg]
    ring
  rw [hP, add_pow, Polynomial.finsetSum_coeff]
  have hterm (j : ℕ) :
      (((C (-x) * X) ^ j * (C (1 + x ^ k)) ^ (n - j) *
        (n.choose j : Polynomial (Polynomial ℤ))).coeff d) =
      if d = j then binomialTerm k n j else 0 := by
    have he :
        (C (-x) * X) ^ j * (C (1 + x ^ k)) ^ (n - j) *
            (n.choose j : Polynomial (Polynomial ℤ)) =
          C (binomialTerm k n j) * X ^ j := by
      simp only [binomialTerm, map_mul, map_pow, map_natCast, mul_pow]
      ring
    rw [he, coeff_C_mul_X_pow]
  simp only [hterm]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hd
    simp only [Finset.mem_range] at hd
    have hnd : n < d := by omega
    simp [binomialTerm, Nat.choose_eq_zero_of_lt hnd]

private theorem geometric_coeff (k h r : ℕ) :
    (∑ n ∈ Finset.range (h + 1), PowerSeries.coeff (h * k + r) (B k ^ n)) =
      ∑ i ∈ Finset.range (h + 1), binomialTerm k (h - i) (r + k * i) := by
  calc
    _ = ∑ i ∈ Finset.range (h + 1), PowerSeries.coeff (h * k + r) (B k ^ (h - i)) := by
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect
          (fun n => PowerSeries.coeff (h * k + r) (B k ^ n)) (h + 1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hih : i ≤ h := by omega
      have hdegree : k * (h - i) + (r + k * i) = h * k + r := by
        calc
          _ = k * ((h - i) + i) + r := by ring
          _ = _ := by rw [Nat.sub_add_cancel hih, Nat.mul_comm k h]
      rw [B_coeff, ite_eq_left (by omega), show h * k + r - k * (h - i) = r + k * i by omega,
        coeff_P_pow]

/-- Exact expansion at quotient `h` and remainder `r`.
The two sums come from the two terms in the numerator.
At index `i` the selected degree is `r + k * i` in both sums. -/
private theorem a_eq_binomial_sums {k h r : ℕ} (hk : 2 ≤ k) (hr : r < k) :
    a k (h * k + r) =
      (∑ i ∈ Finset.range (h + 1), binomialTerm k (h - i) (r + k * i)) -
        x ^ k * ∑ i ∈ Finset.range h, binomialTerm k (h - 1 - i) (r + k * i) := by
  have hbound : h * k + r < k * (h + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k h]
    omega
  rw [a_eq_coeff_sums hk hbound, geometric_coeff k h r]
  cases h with
  | zero => simp [hr.not_ge]
  | succ h =>
    have hm : (h + 1) * k + r = h * k + r + k := by ring
    have hshift : (h + 1) * k + r - k = h * k + r := by omega
    have hlow : h * k + r < k * (h + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k h]
      omega
    rw [ite_eq_left (by omega), hshift,
      Finset.sum_range_succ (fun n => PowerSeries.coeff (h * k + r) (B k ^ n)) (h + 1),
      B_coeff_low k (h + 1) _ hlow, add_zero, geometric_coeff k h r, Nat.add_sub_cancel]

end

/-- The two numerator contributions at the same binomial index. -/
private noncomputable def pairedTerm (N j : ℕ) (x t : ℂ) : ℂ :=
  (-x) ^ j * ((N.choose j : ℂ) * (1 + t) ^ (N - j) -
    t * (((N - 1).choose j : ℂ) * (1 + t) ^ (N - 1 - j)))

/-- Multiplication by `1 + t` factors the paired term, including at `j = N`. -/
private theorem one_add_mul_pairedTerm {N j : ℕ} (hN : 0 < N) (hj : j ≤ N)
    (x t : ℂ) :
    (1 + t) * pairedTerm N j x t =
      (-x) ^ j * (N.choose j : ℂ) * (1 + t) ^ (N - j) *
        (1 + (j : ℂ) / (N : ℂ) * t) := by
  let b : ℂ := 1 + t
  let d := N - j
  let C : ℂ := (N.choose j : ℂ)
  let A : ℂ := ((N - 1).choose j : ℂ)
  have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hchooseNat : (N - 1).choose j * N = N.choose j * (N - j) := by
    simpa only [hpred] using Nat.choose_mul_succ_eq (N - 1) j
  have hchooseCast : A * (N : ℂ) = C * ((N - j : ℕ) : ℂ) := by
    dsimp only [A, C]
    exact_mod_cast hchooseNat
  have hchoose : A = C * (1 - (j : ℂ) / (N : ℂ)) := by
    calc
      A = C * ((N : ℂ) - (j : ℂ)) / (N : ℂ) :=
        (eq_div_iff hN₀).2 (by simpa only [Nat.cast_sub hj] using hchooseCast)
      _ = _ := by rw [mul_div_assoc, sub_div, div_self hN₀]
  have hpower : b * (A * b ^ (d - 1)) = A * b ^ d := by
    by_cases hdiag : j = N
    · have hA : A = 0 := by
        dsimp only [A]
        rw [Nat.choose_eq_zero_of_lt (show N - 1 < j by omega), Nat.cast_zero]
      simp only [hA, zero_mul, mul_zero]
    · have hd : d ≠ 0 := by dsimp only [d]; omega
      rw [mul_left_comm b A, mul_pow_sub_one hd b]
  have hindex : N - 1 - j = d - 1 := by dsimp only [d]; omega
  change b * ((-x) ^ j * (C * b ^ d - t * (A * b ^ (N - 1 - j)))) =
    (-x) ^ j * C * b ^ d * (1 + (j : ℂ) / (N : ℂ) * t)
  rw [hindex]
  calc
    _ = (-x) ^ j * (C * b ^ d * b - t * (b * (A * b ^ (d - 1)))) := by ring
    _ = (-x) ^ j * (C * b ^ d * b - t * (A * b ^ d)) := by rw [hpower]
    _ = _ := by rw [hchoose]; dsimp only [b]; ring

/-- Indices where the upper binomial coefficient can be nonzero. -/
def activeIndices (k h r : ℕ) : Finset ℕ :=
  (Finset.range h).filter (fun i => r + k * i ≤ h - i)

private theorem eval₂_binomialTerm (k N j : ℕ) (x : ℂ) :
    (binomialTerm k N j).eval₂ (Int.castRingHom ℂ) x =
      (-x) ^ j * ((N.choose j : ℂ) * (1 + x ^ k) ^ (N - j)) := by
  simp only [binomialTerm, eval₂_mul, eval₂_pow, eval₂_natCast, eval₂_neg,
    eval₂_X, eval₂_add, eval₂_one]
  ac_rfl

/-- Pair the two sums in the binomial expansion and discard vanishing coefficients. -/
private theorem eval₂_eq_sum_pairedTerm {k h r : ℕ} (hk : 2 ≤ k) (hr : r < k)
    (hh : 0 < h) (x : ℂ) :
    (a k (h * k + r)).eval₂ (Int.castRingHom ℂ) x =
      ∑ i ∈ activeIndices k h r, pairedTerm (h - i) (r + k * i) x (x ^ k) := by
  have hlast : h - h < r + k * h := by
    have hp := Nat.mul_pos (show 0 < k by omega) hh
    omega
  simp only [a_eq_binomial_sums hk hr, eval₂_sub, eval₂_mul, eval₂_X_pow,
    eval₂_finsetSum, eval₂_binomialTerm]
  rw [Finset.sum_range_succ]
  simp only [Nat.choose_eq_zero_of_lt hlast, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range h, pairedTerm (h - i) (r + k * i) x (x ^ k) := by
      apply Finset.sum_congr rfl
      intro i _
      have hpred : h - 1 - i = h - i - 1 := by omega
      rw [hpred, pairedTerm]
      ring
    _ = _ := by
      symm
      refine Finset.sum_subset
        (Finset.filter_subset (fun i => r + k * i ≤ h - i) (Finset.range h)) ?_
      intro i hi hout
      have hmiss : h - i < r + k * i := by
        exact Nat.lt_of_not_ge (fun hle => hout (Finset.mem_filter.mpr ⟨hi, hle⟩))
      have hmiss' : h - i - 1 < r + k * i := by omega
      simp only [pairedTerm, Nat.choose_eq_zero_of_lt hmiss, Nat.choose_eq_zero_of_lt hmiss',
        Nat.cast_zero, zero_mul, mul_zero, sub_zero]

/-- The summand at `i` in the reciprocal variable `z`. -/
noncomputable def reciprocalTerm (k h r i : ℕ) (z : ℂ) : ℂ :=
  let N := h - i
  let p := k * i
  let q := p + i
  let j := r + p
  (N.choose j : ℂ) / (h.choose r : ℂ) *
    (z ^ p * (z - (j : ℂ) / (N : ℂ)) / (1 - z) ^ q)

/-- The reciprocal sum over all active indices, including the term at zero. -/
noncomputable def reciprocalSum (k h r : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ activeIndices k h r, reciprocalTerm k h r i z

private theorem pairedTerm_normalization {k h r i : ℕ} {x z : ℂ}
    (hrh : r ≤ h) (hi : i < h) (hj : r + k * i ≤ h - i)
    (hzt : z * x ^ k = -1) (hu : 1 - z ≠ 0) :
    (1 + x ^ k) * pairedTerm (h - i) (r + k * i) x (x ^ k) =
      ((-x) ^ r * (h.choose r : ℂ) * (-(x ^ k)) * (1 + x ^ k) ^ (h - r)) *
        reciprocalTerm k h r i z := by
  let t := x ^ k
  let b : ℂ := 1 + t
  let u : ℂ := 1 - z
  let p := k * i
  let q := p + i
  let N := h - i
  let j := r + p
  let d := N - j
  let D := h - r
  let C : ℂ := (N.choose j : ℂ)
  let C₀ : ℂ := (h.choose r : ℂ)
  let ratio : ℂ := (j : ℂ) / (N : ℂ)
  let v := z ^ p * (z - ratio)
  let K := (-x) ^ r * C₀ * (-t) * b ^ D
  change b * pairedTerm N j x t = K * (C / C₀ * (v / u ^ q))
  change z * t = -1 at hzt
  have hN : 0 < N := Nat.sub_pos_of_lt hi
  have hjN : j ≤ N := hj
  have hNh : N + i = h := Nat.sub_add_cancel hi.le
  have hdj : d + j = N := Nat.sub_add_cancel hjN
  change d + (r + p) = N at hdj
  have hq : q ≤ D := by dsimp only [D, q]; omega
  have hd : d = D - q := by dsimp only [D, q]; omega
  have hC₀ : C₀ ≠ 0 := by
    dsimp only [C₀]
    exact_mod_cast Nat.choose_ne_zero hrh
  have huq : u ^ q ≠ 0 := pow_ne_zero q hu
  have hbase : b = t * u := by
    change 1 + t = t * (1 - z)
    rw [mul_sub, mul_one, mul_comm t z, hzt, sub_neg_eq_add]
    exact add_comm 1 t
  have hsplit : (-x) ^ j = (-x) ^ r * (-x) ^ p := pow_add _ _ _
  have hpow : (-x) ^ p = z ^ p * t ^ q := by
    calc
      (-x) ^ p = (-1 : ℂ) ^ p * t ^ i := by
        rw [← neg_one_mul x, mul_pow, show x ^ p = t ^ i from pow_mul x k i]
      _ = (z * t) ^ p * t ^ i := by rw [hzt]
      _ = z ^ p * t ^ q := by
        change (z * t) ^ p * t ^ i = z ^ p * t ^ (p + i)
        rw [mul_pow, pow_add, mul_assoc]
  have hlinear : 1 + ratio * t = (-t) * (z - ratio) := by
    calc
      1 + ratio * t = -(z * t) + ratio * t := by rw [hzt, neg_neg]
      _ = _ := by ring
  have hpowers : t ^ q * u ^ q * b ^ d = b ^ D := by
    calc
      _ = b ^ q * b ^ d := by rw [← mul_pow, ← hbase]
      _ = _ := by rw [hd]; exact pow_mul_pow_sub b hq
  have hfactor : b * pairedTerm N j x t =
      (-x) ^ j * C * b ^ d * (1 + ratio * t) :=
    one_add_mul_pairedTerm hN hjN x t
  have hcancel : C₀ * (C / C₀) = C := by
    rw [mul_comm C₀, div_mul_cancel₀ _ hC₀]
  apply mul_right_cancel₀ huq
  calc
    (b * pairedTerm N j x t) * u ^ q =
        ((-x) ^ r * C * (-t) * v) * (t ^ q * u ^ q * b ^ d) := by
      rw [hfactor, hsplit, hpow, hlinear]
      dsimp only [v]
      ac_rfl
    _ = ((-x) ^ r * (C₀ * (C / C₀)) * (-t) * b ^ D) * (v / u ^ q * u ^ q) := by
      rw [hpowers, hcancel, div_mul_cancel₀ _ huq]
      ac_rfl
    _ = (K * (C / C₀ * (v / u ^ q))) * u ^ q := by
      dsimp only [K]
      ac_rfl

/-- The common factor is exact even when an active index satisfies `j = N`. -/
private theorem one_add_mul_eval₂_eq_reciprocalSum {k h r : ℕ} {x : ℂ}
    (hk : 2 ≤ k) (hr : r < k) (hrh : r < h) (hx : x ≠ 0) (ht : x ^ k ≠ -1) :
    let t := x ^ k
    let z := (-1 : ℂ) / t
    (1 + t) * (a k (h * k + r)).eval₂ (Int.castRingHom ℂ) x =
      ((-x) ^ r * (h.choose r : ℂ) * (-t) * (1 + t) ^ (h - r)) *
        reciprocalSum k h r z := by
  intro t z
  have hh : 0 < h := Nat.zero_lt_of_lt hrh
  have hzt : z * t = -1 := div_mul_cancel₀ _ (pow_ne_zero k hx)
  have hu : 1 - z ≠ 0 := by
    intro hu
    have hz : z = 1 := (sub_eq_zero.mp hu).symm
    rw [hz, one_mul] at hzt
    exact ht hzt
  rw [eval₂_eq_sum_pairedTerm hk hr hh, reciprocalSum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change i ∈ (Finset.range h).filter (fun i => r + k * i ≤ h - i) at hi
  have hi' : i ∈ Finset.range h ∧ r + k * i ≤ h - i := Finset.mem_filter.mp hi
  exact pairedTerm_normalization hrh.le (Finset.mem_range.mp hi'.1) hi'.2 hzt hu

/-- Transfer the root equation in Mane's amplitude definition to the reciprocal sum. -/
theorem eval_map_eq_zero_iff_reciprocalSum_eq_zero {k h r : ℕ} {x : ℂ}
    (hk : 2 ≤ k) (hr : r < k) (hrh : r < h) (hx : x ≠ 0) (ht : x ^ k ≠ -1) :
    ((a k (h * k + r)).map (Int.castRingHom ℂ)).eval x = 0 ↔
      reciprocalSum k h r ((-1 : ℂ) / x ^ k) = 0 := by
  have hb : (1 : ℂ) + x ^ k ≠ 0 := by
    intro hb
    exact ht (add_eq_zero_iff_eq_neg.mp ((add_comm (1 : ℂ) (x ^ k)).symm.trans hb))
  have hC₀ : (h.choose r : ℂ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hrh.le
  have hK : (-x) ^ r * (h.choose r : ℂ) * (-(x ^ k)) * (1 + x ^ k) ^ (h - r) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero r (neg_ne_zero.mpr hx)) hC₀)
        (neg_ne_zero.mpr (pow_ne_zero k hx)))
      (pow_ne_zero (h - r) hb)
  have hnormalize := one_add_mul_eval₂_eq_reciprocalSum hk hr hrh hx ht
  dsimp only at hnormalize
  rw [Polynomial.eval_map]
  constructor
  · intro he
    rw [he, mul_zero] at hnormalize
    exact (mul_eq_zero.mp hnormalize.symm).resolve_left hK
  · intro hf
    rw [hf, mul_zero] at hnormalize
    exact (mul_eq_zero.mp hnormalize).resolve_left hb

/-- Split off `i = 0` to obtain the affine term and the positive-index tail. -/
theorem reciprocalSum_eq_affine_add_tail {k h r : ℕ} (hh : 0 < h) (hrh : r ≤ h)
    (z : ℂ) :
    reciprocalSum k h r z = (z - (r : ℂ) / (h : ℂ)) +
      ∑ i ∈ (activeIndices k h r).erase 0, reciprocalTerm k h r i z := by
  have hzero : 0 ∈ activeIndices k h r := by
    unfold activeIndices
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, by simpa using hrh⟩
  have hC₀ : (h.choose r : ℂ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hrh
  have hlead : reciprocalTerm k h r 0 z = z - (r : ℂ) / (h : ℂ) := by
    simp only [reciprocalTerm, Nat.sub_zero, mul_zero, add_zero, div_self hC₀,
      pow_zero, one_mul, div_one]
  unfold reciprocalSum
  rw [← Finset.add_sum_erase _ _ hzero, hlead]

/-- The term remaining after extracting one reciprocal variable when `r = 0`. -/
noncomputable def zeroRemainderTerm (k h i : ℕ) (z : ℂ) : ℂ :=
  let N := h - i
  let p := k * i
  (N.choose p : ℂ) * (z ^ (p - 1) * (z - (p : ℂ) / (N : ℂ)) / (1 - z) ^ (p + i))

/-- Removing the factor at the origin gives a sum with constant leading term one. -/
private theorem reciprocalSum_zero_eq_mul {k h : ℕ} (hk : 0 < k) (hh : 0 < h) (z : ℂ) :
    reciprocalSum k h 0 z =
      z * (1 + ∑ i ∈ (activeIndices k h 0).erase 0, zeroRemainderTerm k h i z) := by
  rw [reciprocalSum_eq_affine_add_tail hh (Nat.zero_le h), Nat.cast_zero, zero_div, sub_zero,
    mul_add, mul_one, Finset.mul_sum]
  apply congrArg (fun v : ℂ => z + v)
  apply Finset.sum_congr rfl
  intro i hi
  have hp : 0 < k * i :=
    Nat.mul_pos hk (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)
  have hpow : z ^ (k * i) = z * z ^ (k * i - 1) := (mul_pow_sub_one hp.ne' z).symm
  simp only [reciprocalTerm, zeroRemainderTerm, zero_add, Nat.choose_zero_right,
    Nat.cast_one, hpow, div_eq_mul_inv, inv_one, mul_one]
  ac_rfl

/-- At a nonzero evaluation point with `r = 0`, the remaining sum gives the root equation. -/
theorem eval_map_eq_zero_iff_zeroRemainder_eq_zero {k h : ℕ} {x : ℂ}
    (hk : 2 ≤ k) (hh : 0 < h) (hx : x ≠ 0) (ht : x ^ k ≠ -1) :
    ((a k (h * k)).map (Int.castRingHom ℂ)).eval x = 0 ↔
      let z := (-1 : ℂ) / x ^ k
      1 + ∑ i ∈ (activeIndices k h 0).erase 0, zeroRemainderTerm k h i z = 0 := by
  dsimp only
  have hkpos : 0 < k := by omega
  have hz : (-1 : ℂ) / x ^ k ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero k hx)
  have hroot : ((a k (h * k)).map (Int.castRingHom ℂ)).eval x = 0 ↔
      reciprocalSum k h 0 ((-1 : ℂ) / x ^ k) = 0 :=
    eval_map_eq_zero_iff_reciprocalSum_eq_zero hk hkpos hh hx ht
  rw [hroot, reciprocalSum_zero_eq_mul hkpos hh, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hz, Or.inr⟩

/-- Below the diagonal both binomial sums vanish. -/
theorem a_eq_zero_of_quotient_lt_remainder {k h r : ℕ} (hk : 2 ≤ k) (hr : r < k)
    (hhr : h < r) : a k (h * k + r) = 0 := by
  have hfirst : (∑ i ∈ Finset.range (h + 1), binomialTerm k (h - i) (r + k * i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hlt : h - i < r + k * i := by omega
    simp only [binomialTerm, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have hsecond : (∑ i ∈ Finset.range h, binomialTerm k (h - 1 - i) (r + k * i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hlt : h - 1 - i < r + k * i := by omega
    simp only [binomialTerm, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [a_eq_binomial_sums hk hr, hfirst, hsecond, mul_zero, sub_self]

/-- On the diagonal the only surviving coefficient is the first binomial term. -/
theorem a_eq_neg_X_pow_on_diagonal {k r : ℕ} (hk : 2 ≤ k) (hr : r < k) :
    a k (r * k + r) = (-(X : Polynomial ℤ)) ^ r := by
  have hfirst : (∑ i ∈ Finset.range (r + 1), binomialTerm k (r - i) (r + k * i)) =
      binomialTerm k r r := by
    calc
      _ = binomialTerm k (r - 0) (r + k * 0) := by
        apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ r))
        intro i _ hi
        have hlt : r - i < r + k * i := by
          have hp := Nat.mul_pos (show 0 < k by omega) (Nat.pos_of_ne_zero hi)
          omega
        simp only [binomialTerm, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      _ = _ := by simp only [Nat.sub_zero, mul_zero, add_zero]
  have hsecond : (∑ i ∈ Finset.range r, binomialTerm k (r - 1 - i) (r + k * i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hir := Finset.mem_range.mp hi
    have hlt : r - 1 - i < r + k * i := by omega
    simp only [binomialTerm, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [a_eq_binomial_sums hk hr, hfirst, hsecond, mul_zero, sub_zero]
  simp only [binomialTerm, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]

end D5.S3.Zeros.NegativeIndexFibonacciReciprocal
