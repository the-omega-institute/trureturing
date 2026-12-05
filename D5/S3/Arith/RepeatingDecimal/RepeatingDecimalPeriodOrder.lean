/- GID: D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder
   generality: G
   mirror-B: D5/B/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Long-division remainder and digit periods are the multiples of a modular order. -/

module

public import D5.S3.Arith.RepeatingDecimal.RepeatingDecimalQuotient
public import D5.S3.Arith.Congruence.NonunitMultiplicationPeriod

/-!
# Exact periods of long division

For natural `b`, `p < q`, the remainder stream of fractional long division has
period `k` exactly when the multiplicative order of `b` modulo `q / gcd p q`
divides `k`. For `b > 0` the digit stream has the same periods. When
`q / gcd p q ≤ b ^ m`, agreement of the first `m` digits after a shift by `k`
already forces the same divisibility: the digits depend only on the reduced
fraction, and equal digit prefixes from two remainders below the reduced
denominator `q'` give `b ^ m * |r - s| < q'`.
-/

@[expose] public section

namespace D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder

open D5.S3.Arith.RepeatingDecimal.RepeatingDecimalQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Continuing long division from the remainder at step `n`. -/
private theorem remainder_add (b p q n i : ℕ) :
    remainder b p q (n + i) = remainder b (remainder b p q n) q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change b * remainder b p q (n + i) % q = b * remainder b (remainder b p q n) q i % q
    rw [ih]

private theorem digit_add (b p q n i : ℕ) :
    digit b p q (n + i) = digit b (remainder b p q n) q i := by
  simp only [digit, remainder_add]

/-- Scaling numerator and denominator by `g` scales every remainder by `g`. -/
private theorem remainder_mul (b p q g n : ℕ) :
    remainder b (g * p) (g * q) n = g * remainder b p q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b * remainder b (g * p) (g * q) n % (g * q) = g * (b * remainder b p q n % q)
    rw [ih, Nat.mul_left_comm, Nat.mul_mod_mul_left]

/-- The digits depend only on the reduced fraction `p / gcd p q` over `q / gcd p q`. -/
private theorem digit_reduce {b p q : ℕ} (hq : 0 < q) (n : ℕ) :
    digit b p q n = digit b (p / Nat.gcd p q) (q / Nat.gcd p q) n := by
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right p hq
  calc
    digit b p q n = digit b (Nat.gcd p q * (p / Nat.gcd p q))
        (Nat.gcd p q * (q / Nat.gcd p q)) n := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left p q), Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]
    _ = digit b (p / Nat.gcd p q) (q / Nat.gcd p q) n := by
      simp only [digit, remainder_mul, Nat.mul_left_comm b, Nat.mul_div_mul_left _ _ hg]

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

/-- The window statement under the unreduced bound `q ≤ b ^ m`. -/
private theorem digit_window_of_le {b p q m : ℕ} (hp : p < q) (hm : q ≤ b ^ m) (k : ℕ) :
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
    · exact (digit_window_of_le hp (Nat.lt_pow_self hb1).le k).mp fun i _ => h i
    · have hb' : b = 1 := by omega
      subst hb'
      have hconst : ∀ n, remainder 1 p q n = p := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          change 1 * remainder 1 p q n % q = p
          rw [ih, Nat.one_mul, Nat.mod_eq_of_lt hp]
      exact (remainder_periodic_iff hp k).mp fun n => by rw [hconst, hconst]
  · intro h n
    simp only [digit, (remainder_periodic_iff hp k).mpr h]

/-- For `q / gcd p q ≤ b ^ m`, the first `m` digits repeat after a shift by `k` exactly when
the multiplicative order of `b` modulo `q / gcd p q` divides `k`. -/
theorem digit_window_iff {b p q m : ℕ} (hp : p < q) (hm : q / Nat.gcd p q ≤ b ^ m) (k : ℕ) :
    (∀ i < m, digit b p q (i + k) = digit b p q i) ↔
      orderOf (b : ZMod (q / Nat.gcd p q)) ∣ k := by
  have hq : 0 < q := Nat.zero_lt_of_lt hp
  have hcop : Nat.Coprime (p / Nat.gcd p q) (q / Nat.gcd p q) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right p hq)
  have hlt : p / Nat.gcd p q < q / Nat.gcd p q :=
    Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right p q) hp
  have key := digit_window_of_le (b := b) hlt hm k
  rw [hcop.gcd_eq_one, Nat.div_one] at key
  simpa only [← digit_reduce hq] using key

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

/-- `2 / 14` in base `10`: the unreduced fraction has the period `6` of `1 / 7`, and since
`14 / gcd 2 14 = 7 ≤ 10` one digit detects it, although `10 < 14`. -/
example : orderOf ((10 : ℕ) : ZMod (14 / Nat.gcd 2 14)) = 6 ∧
    (∀ n, remainder 10 2 14 (n + 6) = remainder 10 2 14 n) ∧
    ¬ (∀ n, remainder 10 2 14 (n + 3) = remainder 10 2 14 n) ∧
    ¬ 14 ≤ 10 ^ 1 ∧
    ∀ k, (∀ i < 1, digit 10 2 14 (i + k) = digit 10 2 14 i) ↔ 6 ∣ k := by
  have hord : orderOf ((10 : ℕ) : ZMod (14 / Nat.gcd 2 14)) = 6 := by
    rw [show 14 / Nat.gcd 2 14 = 7 by norm_num, orderOf_eq_iff (by norm_num)]
    decide
  refine ⟨hord, (remainder_periodic_iff (by norm_num) 6).mpr (by rw [hord]), ?_, by norm_num,
    fun k => by rw [digit_window_iff (by norm_num) (by norm_num), hord]⟩
  rw [remainder_periodic_iff (by norm_num), hord]
  norm_num

/-- `1 / 6` in base `10`: `10` is not a unit modulo `6`, so the order is `0` and no positive
shift is a period. -/
example : orderOf ((10 : ℕ) : ZMod (6 / Nat.gcd 1 6)) = 0 ∧
    ∀ k, 0 < k → ¬ (∀ n, remainder 10 1 6 (n + k) = remainder 10 1 6 n) := by
  have hord : orderOf ((10 : ℕ) : ZMod (6 / Nat.gcd 1 6)) = 0 := by
    rw [show 6 / Nat.gcd 1 6 = 6 by norm_num, orderOf_eq_zero_iff]
    intro h
    have hu := h.isUnit
    rw [ZMod.isUnit_iff_coprime] at hu
    norm_num at hu
  refine ⟨hord, fun k hk h => ?_⟩
  have hdvd := (remainder_periodic_iff (by norm_num) k).mp h
  rw [hord, zero_dvd_iff] at hdvd
  omega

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

/-- With `17 / gcd 3 17 = 17 > 10`, one digit does not detect periods of `3 / 17`: the first
digit returns at shift `15`, although the order of `10` modulo `17` does not divide `15`. -/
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
