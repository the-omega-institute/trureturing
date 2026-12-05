/- GID: D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder
   generality: G
   mirror-B: D5/B/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Long-division remainder and digit periods are exactly the multiples of a multiplicative order. -/

module

public import D5.S3.Arith.RepeatingDecimal.RepeatingDecimalQuotient
public import D5.S3.Arith.Congruence.NonunitMultiplicationPeriod

/-!
# Exact periods of long division

For natural `b`, `p < q`, the remainder stream of fractional long division has
period `k` exactly when the multiplicative order of `b` modulo `q / gcd p q`
divides `k`. For `b > 0` the digit stream has the same periods. When
`q ≤ b ^ m`, agreement of the first `m` digits after a shift by `k` already
forces the same divisibility: equal digit prefixes from two remainders below
`q` give `b ^ m * |r - s| < q`.
-/

@[expose] public section

namespace D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder

open D5.S3.Arith.RepeatingDecimal.RepeatingDecimalQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false

private theorem remainder_lt {b p q : ℕ} (hp : p < q) (n : ℕ) :
    remainder b p q n < q := by
  cases n with
  | zero => exact hp
  | succ n => exact Nat.mod_lt _ (Nat.zero_lt_of_lt hp)

/-- Continuing long division from the remainder at step `n`. -/
private theorem remainder_add (b p q n i : ℕ) :
    remainder b p q (n + i) = remainder b (remainder b p q n) q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show b * remainder b p q (n + i) % q = b * remainder b (remainder b p q n) q i % q
    rw [ih]

private theorem digit_add (b p q n i : ℕ) :
    digit b p q (n + i) = digit b (remainder b p q n) q i := by
  simp only [digit, remainder_add]

/-- The remainder is the residue of `b ^ n * p`; this is the conserved invariant read modulo `q`. -/
private theorem remainder_cast (b p q n : ℕ) :
    ((remainder b p q n : ℕ) : ZMod q) = (b : ZMod q) ^ n * (p : ZMod q) := by
  have h := congrArg (fun x : ℕ => (x : ZMod q)) (long_division_invariant b p q n)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_mul,
    zero_add] using h

/-- A shift is a period of the remainder stream exactly when the start value returns. -/
private theorem periodic_iff_return {b p q : ℕ} (k : ℕ) :
    (∀ n, remainder b p q (n + k) = remainder b p q n) ↔ remainder b p q k = p := by
  constructor
  · intro h
    simpa [remainder] using h 0
  · intro h n
    rw [Nat.add_comm, remainder_add, h]

private theorem prefix_congr {b q r s : ℕ} :
    ∀ {m : ℕ}, (∀ i < m, digit b r q i = digit b s q i) →
      longDivisionPrefix b r q m = longDivisionPrefix b s q m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [longDivisionPrefix]
    rw [prefix_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

/-- Two remainders below `q` with the same first `m` digits coincide once `q ≤ b ^ m`. -/
private theorem eq_of_digit_eq {b q r s m : ℕ} (hr : r < q) (hs : s < q) (hm : q ≤ b ^ m)
    (h : ∀ i < m, digit b r q i = digit b s q i) : r = s := by
  have hr' := long_division_invariant b r q m
  have hs' := long_division_invariant b s q m
  rw [prefix_congr h] at hr'
  have hrm := remainder_lt (b := b) hr m
  have hsm := remainder_lt (b := b) hs m
  rcases Nat.lt_trichotomy r s with hlt | heq | hgt
  · have hmul : b ^ m * (r + 1) ≤ b ^ m * s := Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_succ] at hmul
    omega
  · exact heq
  · have hmul : b ^ m * (s + 1) ≤ b ^ m * r := Nat.mul_le_mul_left _ hgt
    rw [Nat.mul_succ] at hmul
    omega

/-- The periods of the long-division remainder stream of `p / q` are exactly the
multiples of the multiplicative order of `b` modulo `q / gcd p q`; order `0`
means that no positive shift is a period. -/
theorem remainder_periodic_iff {b p q : ℕ} (hp : p < q) (k : ℕ) :
    (∀ n, remainder b p q (n + k) = remainder b p q n) ↔
      orderOf (b : ZMod (q / Nat.gcd p q)) ∣ k := by
  rw [periodic_iff_return, orderOf_dvd_iff_pow_eq_one,
    ← D5.S3.Arith.Congruence.NonunitMultiplicationPeriod.isPeriodicPt_mul_natCast_iff
      q b p k (Nat.zero_lt_of_lt hp),
    Function.IsPeriodicPt, Function.IsFixedPt, mul_left_iterate_apply, ← remainder_cast,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (remainder_lt hp k), Nat.mod_eq_of_lt hp]

/-- For `q ≤ b ^ m`, the first `m` digits repeat after a shift by `k` exactly when
the multiplicative order of `b` modulo `q / gcd p q` divides `k`. -/
theorem digit_window_iff {b p q m : ℕ} (hp : p < q) (hm : q ≤ b ^ m) (k : ℕ) :
    (∀ i < m, digit b p q (i + k) = digit b p q i) ↔
      orderOf (b : ZMod (q / Nat.gcd p q)) ∣ k := by
  rw [← remainder_periodic_iff hp]
  constructor
  · intro h
    rw [periodic_iff_return]
    refine eq_of_digit_eq (remainder_lt hp k) hp hm fun i hi => ?_
    rw [← digit_add, Nat.add_comm]
    exact h i hi
  · intro h i _
    simp only [digit, h]

/-- For positive `b`, the periods of the long-division digit stream of `p / q` are exactly
the multiples of the multiplicative order of `b` modulo `q / gcd p q`. -/
theorem digit_periodic_iff {b p q : ℕ} (hb : 0 < b) (hp : p < q) (k : ℕ) :
    (∀ n, digit b p q (n + k) = digit b p q n) ↔
      orderOf (b : ZMod (q / Nat.gcd p q)) ∣ k := by
  constructor
  · intro h
    rcases Nat.lt_or_ge 1 b with hb1 | hb1
    · exact (digit_window_iff hp (Nat.lt_pow_self hb1).le k).mp fun i _ => h i
    · have hb' : b = 1 := by omega
      subst hb'
      have hconst : ∀ n, remainder 1 p q n = p := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          show 1 * remainder 1 p q n % q = p
          rw [ih, Nat.one_mul, Nat.mod_eq_of_lt hp]
      exact (remainder_periodic_iff hp k).mp fun n => by rw [hconst, hconst]
  · intro h n
    simp only [digit, (remainder_periodic_iff hp k).mpr h]

/-! ## Instances and boundary cases -/

/-- `1 / 7` in base `10`: remainders `1, 3, 2, 6, 4, 5` have exact period `6`. -/
example : orderOf ((10 : ℕ) : ZMod (7 / Nat.gcd 1 7)) = 6 ∧
    (∀ n, remainder 10 1 7 (n + 6) = remainder 10 1 7 n) ∧
    ¬ (∀ n, remainder 10 1 7 (n + 3) = remainder 10 1 7 n) ∧
    ¬ (∀ n, remainder 10 1 7 (n + 2) = remainder 10 1 7 n) := by
  have hord : orderOf ((10 : ℕ) : ZMod (7 / Nat.gcd 1 7)) = 6 := by
    rw [show 7 / Nat.gcd 1 7 = 7 by norm_num, orderOf_eq_iff (by norm_num)]
    decide
  refine ⟨hord, (remainder_periodic_iff (by norm_num) 6).mpr (by rw [hord]), ?_, ?_⟩
  · rw [remainder_periodic_iff (by norm_num), hord]
    norm_num
  · rw [remainder_periodic_iff (by norm_num), hord]
    norm_num

/-- The digit statement also covers `1 / 7`, together with the one-digit window `10 ≥ 7`. -/
example : (∀ n, digit 10 1 7 (n + 6) = digit 10 1 7 n) ∧
    ¬ (∀ n, digit 10 1 7 (n + 3) = digit 10 1 7 n) ∧
    (∀ i < 1, digit 10 1 7 (i + 6) = digit 10 1 7 i) := by
  have hord : orderOf ((10 : ℕ) : ZMod (7 / Nat.gcd 1 7)) = 6 := by
    rw [show 7 / Nat.gcd 1 7 = 7 by norm_num, orderOf_eq_iff (by norm_num)]
    decide
  refine ⟨(digit_periodic_iff (by norm_num) (by norm_num) 6).mpr (by rw [hord]), ?_,
    (digit_window_iff (m := 1) (by norm_num) (by norm_num) 6).mpr (by rw [hord])⟩
  rw [digit_periodic_iff (by norm_num) (by norm_num), hord]
  norm_num

/-- Without `p < q` the recursion starts outside the residues: `8 / 7` has no period `6`. -/
example : orderOf ((10 : ℕ) : ZMod (7 / Nat.gcd 8 7)) ∣ 6 ∧
    ¬ (∀ n, remainder 10 8 7 (n + 6) = remainder 10 8 7 n) := by
  refine ⟨?_, fun h => absurd (h 0) (by decide)⟩
  rw [show 7 / Nat.gcd 8 7 = 7 by norm_num, orderOf_dvd_iff_pow_eq_one]
  decide

/-- Base `0` makes every digit `0`, so `0 < b` cannot be dropped from the digit statement. -/
example : (∀ n, digit 0 1 2 (n + 1) = digit 0 1 2 n) ∧
    ¬ orderOf ((0 : ℕ) : ZMod (2 / Nat.gcd 1 2)) ∣ 1 := by
  refine ⟨fun n => by simp [digit], ?_⟩
  rw [show 2 / Nat.gcd 1 2 = 2 by norm_num, orderOf_dvd_iff_pow_eq_one]
  decide

/-- With `10 < 17`, one digit does not detect periods of `3 / 17`: the first digit returns
at shift `15`, although the order of `10` modulo `17` does not divide `15`. -/
example : (∀ i < 1, digit 10 3 17 (i + 15) = digit 10 3 17 i) ∧
    ¬ orderOf ((10 : ℕ) : ZMod (17 / Nat.gcd 3 17)) ∣ 15 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    decide
  · rw [show 17 / Nat.gcd 3 17 = 17 by norm_num, orderOf_dvd_iff_pow_eq_one]
    decide

#print axioms remainder_periodic_iff
#print axioms digit_window_iff
#print axioms digit_periodic_iff

end D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder
