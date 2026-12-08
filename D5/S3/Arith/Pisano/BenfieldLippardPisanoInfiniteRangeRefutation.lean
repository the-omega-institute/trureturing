/- GID: D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.claim; result=D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.result; claim=D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.claim
   digest: The (3, 4) sequence has at most two zeros per least eventual period for every m > 1. -/

import Mathlib.Algebra.Ring.Units
import Mathlib.Data.ZMod.Units
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Arith.Pisano.BenfieldLippardPisanoInfiniteRangeRefutation

/-- The integer sequence in Benfield and Lippard, arXiv:2407.20048v2, §4. -/
def fib (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * fib a b (n + 1) + b * fib a b n

/-- The sequence modulo `m` repeats with shift `period` from `start` onward. -/
def TailPeriod (a b : ℤ) (m start period : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → (fib a b (n + period) : ZMod m) = (fib a b n : ZMod m)

/-- The least positive shift that is a period from some start onward modulo `m`. -/
structure IsLeastEventualPeriod (a b : ℤ) (m period : ℕ) : Prop where
  positive : 0 < period
  eventual : ∃ start : ℕ, TailPeriod a b m start period
  minimal : ∀ other : ℕ, 0 < other → (∃ start : ℕ, TailPeriod a b m start other) →
    period ≤ other

/-- The number of zero residues in the half-open period block. A block with no zeros has count 0. -/
def zeroCount (a b : ℤ) (m start period : ℕ) : ℕ :=
  ((Finset.Ico start (start + period)).filter fun n => (fib a b n : ZMod m) = 0).card

/-- The pair falls outside cases (i)–(v) of Conjecture 5.3. The modulus-dependent
parts of (i) and (ii) together cover the same three pairs for all `m > 1`. -/
def OutsidePrintedCases (a b : ℤ) : Prop :=
  ¬ ((a, b) ∈ ({(0, 1), (1, 0), (-1, -1), (-2, -1), (2, -1)} : Finset (ℤ × ℤ)) ∨
    (a, b) ∈ ({(-1, 0), (1, -1), (0, -1)} : Finset (ℤ × ℤ)) ∨
    (b = 1 ∧ a ≠ 0) ∨
    (b = -1 ∧ a ∉ ({-2, -1, 0, 1, 2} : Finset ℤ)) ∨
    (b ≠ 1 ∧ b ≠ -1 ∧ |a| - |b| = 1))

/-- Benfield and Lippard, arXiv:2407.20048v2, p. 15, Conjecture 5.3(vi).
An infinite range of natural zero counts has a value above every natural bound. -/
def claim : Prop :=
  ∀ a b : ℤ, OutsidePrintedCases a b → ∀ bound : ℕ,
    ∃ m start period : ℕ, 1 < m ∧ IsLeastEventualPeriod a b m period ∧
      TailPeriod a b m start period ∧ bound < zeroCount a b m start period

private theorem five_mul_fib : ∀ n : ℕ, 5 * fib 3 4 n = 4 ^ n - (-1) ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => calc
      5 * fib 3 4 (n + 2) = 5 * (3 * fib 3 4 (n + 1) + 4 * fib 3 4 n) := rfl
      _ = 3 * (5 * fib 3 4 (n + 1)) + 4 * (5 * fib 3 4 n) := by ring
      _ = 4 ^ ((n + 1) + 1) - (-1) ^ ((n + 1) + 1) := by
        rw [five_mul_fib (n + 1), five_mul_fib n]
        rw [pow_succ (4 : ℤ) (n + 1), pow_succ (-1 : ℤ) (n + 1),
          pow_succ (4 : ℤ) n, pow_succ (-1 : ℤ) n]
        ring

private theorem fib_odd_succ (n : ℕ) : Odd (fib 3 4 (n + 1)) := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := odd_iff_exists_bit1.mp ih
    apply odd_iff_exists_bit1.mpr
    refine ⟨3 * k + 2 * fib 3 4 n + 1, ?_⟩
    change 3 * fib 3 4 (n + 1) + 4 * fib 3 4 n =
      2 * (3 * k + 2 * fib 3 4 n + 1) + 1
    rw [hk]
    ring

private theorem no_positive_zero_even {m n : ℕ} (hm : 2 ∣ m) (hn : 0 < n) :
    (fib 3 4 n : ZMod m) ≠ 0 := by
  intro hzero
  have hdiv : (2 : ℤ) ∣ fib 3 4 n :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hm)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero)
  have hz : (fib 3 4 n : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
  cases n with
  | zero => omega
  | succ n =>
    have hone : (fib 3 4 (n + 1) : ZMod 2) = 1 :=
      ZMod.intCast_eq_one_iff_odd.mpr (fib_odd_succ n)
    exact (by decide : (1 : ZMod 2) ≠ 0) (hone.symm.trans hz)

private theorem odd_modulus_period_and_zero_spacing (m : ℕ) (hm : ¬ 2 ∣ m) :
    ∃ z : ℕ, 0 < z ∧ TailPeriod 3 4 m 0 (2 * z) ∧
      ∀ n : ℕ, (fib 3 4 n : ZMod m) = 0 → z ∣ n := by
  have htwo : Nat.Coprime 2 (5 * m) :=
    Nat.Coprime.mul_right (by decide : Nat.Coprime 2 5)
      (Nat.prime_two.coprime_iff_not_dvd.mpr hm)
  have hfour : Nat.Coprime 4 (5 * m) := htwo.pow_left 2
  let u : (ZMod (5 * m))ˣ := -ZMod.unitOfCoprime 4 hfour
  let z := orderOf u
  have hunitPow (n : ℕ) : (u : ZMod (5 * m)) ^ n = (-1) ^ n * 4 ^ n := by
    simpa only [u, Units.val_neg, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      neg_pow (4 : ZMod (5 * m)) n
  have hclosed (n : ℕ) :
      ((5 * fib 3 4 n : ℤ) : ZMod (5 * m)) = (4 : ZMod (5 * m)) ^ n - (-1) ^ n := by
    rw [five_mul_fib]
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  refine ⟨z, orderOf_pos u, ?_, ?_⟩
  · have hneg : (-1 : ZMod (5 * m)) ^ (2 * z) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    have hp : u ^ (2 * z) = 1 := by
      rw [Nat.mul_comm 2 z, pow_mul, show u ^ z = 1 from pow_orderOf_eq_one u, one_pow]
    have hfourPow : (4 : ZMod (5 * m)) ^ (2 * z) = 1 := by
      have h := congrArg (fun v : (ZMod (5 * m))ˣ => (v : ZMod (5 * m))) hp
      rwa [Units.val_pow_eq_pow_val, Units.val_one, hunitPow, hneg, one_mul] at h
    intro n _
    have hscaled :
        ((5 * fib 3 4 (n + 2 * z) : ℤ) : ZMod (5 * m)) =
          ((5 * fib 3 4 n : ℤ) : ZMod (5 * m)) := by
      simp only [hclosed, pow_add, hfourPow, hneg, mul_one]
    -- Cancel the scale factor in integer divisibility at modulus `5 * m`.
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hscaled
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_sub] at hd
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      ((mul_dvd_mul_iff_left (by decide : (5 : ℤ) ≠ 0)).mp hd)
  · intro n hn
    have hdiv : ((5 * m : ℕ) : ℤ) ∣ 5 * fib 3 4 n := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_dvd_mul_left 5 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn)
    have heq : (4 : ZMod (5 * m)) ^ n = (-1) ^ n :=
      sub_eq_zero.mp ((hclosed n).symm.trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv))
    change orderOf u ∣ n
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, hunitPow, heq,
      ← mul_pow, neg_one_mul, neg_neg, one_pow]

private theorem card_le_two_of_dvd {z start period : ℕ} (hz : 0 < z)
    (hperiod : period ≤ 2 * z) (indices : Finset ℕ)
    (hinterval : indices ⊆ Finset.Ico start (start + period))
    (hmultiple : ∀ n ∈ indices, z ∣ n) : indices.card ≤ 2 := by
  let first := (start + z - 1) / z
  have hfirst : start ≤ first * z := by
    have hrem := Nat.mod_lt (start + z - 1) hz
    have hsplit := Nat.mod_add_div (start + z - 1) z
    rw [mul_comm z] at hsplit
    change (start + z - 1) % z + first * z = start + z - 1 at hsplit
    omega
  calc
    indices.card ≤ (Finset.Ico first (first + 2)).card := by
      apply Finset.card_le_card_of_injOn (fun n : ℕ => n / z)
      · intro n hn
        change n ∈ indices at hn
        obtain ⟨hnlow, hnhigh⟩ := Finset.mem_Ico.mp (hinterval hn)
        have hnexact := Nat.div_mul_cancel (hmultiple n hn)
        change n / z ∈ Finset.Ico first (first + 2)
        apply Finset.mem_Ico.mpr
        constructor
        · have hlt : start + z - 1 < (n / z + 1) * z := by
            rw [Nat.add_mul, Nat.one_mul, hnexact]
            omega
          have hquot := (Nat.div_lt_iff_lt_mul hz).2 hlt
          change first < n / z + 1 at hquot
          omega
        · apply (Nat.div_lt_iff_lt_mul hz).2
          rw [Nat.add_mul]
          omega
      · intro n hn k hk heq
        change n ∈ indices at hn
        change k ∈ indices at hk
        change n / z = k / z at heq
        calc
          n = n / z * z := (Nat.div_mul_cancel (hmultiple n hn)).symm
          _ = k / z * z := congrArg (fun q : ℕ => q * z) heq
          _ = k := Nat.div_mul_cancel (hmultiple k hk)
    _ = 2 := by rw [Nat.card_Ico]; omega

/-- The `(3, 4)` recurrence has at most two zeros per least eventual period,
at every valid tail start and every modulus greater than one. -/
private theorem zeroCount_le_two (m start period : ℕ) (_hm : 1 < m)
    (hleast : IsLeastEventualPeriod 3 4 m period) (htail : TailPeriod 3 4 m start period) :
    zeroCount 3 4 m start period ≤ 2 := by
  by_cases hm : 2 ∣ m
  · have hstart : 0 < start := by
      by_cases hs : start = 0
      · subst start
        have hz : (fib 3 4 period : ZMod m) = 0 := by
          simpa only [Nat.zero_add, fib, Int.cast_zero] using htail 0 (Nat.le_refl 0)
        exact (no_positive_zero_even hm hleast.positive hz).elim
      · exact Nat.pos_of_ne_zero hs
    have hempty : ((Finset.Ico start (start + period)).filter
        fun n => (fib 3 4 n : ZMod m) = 0) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn
      exact no_positive_zero_even hm (lt_of_lt_of_le hstart (Finset.mem_Ico.mp hn).1)
    rw [zeroCount, hempty, Finset.card_empty]
    exact Nat.zero_le 2
  · obtain ⟨z, hz, hperiod, hmultiple⟩ := odd_modulus_period_and_zero_spacing m hm
    have hle := hleast.minimal (2 * z) (by omega) ⟨0, hperiod⟩
    unfold zeroCount
    apply card_le_two_of_dvd hz hle
    · intro n hn
      exact (Finset.mem_filter.mp hn).1
    · intro n hn
      exact hmultiple n (Finset.mem_filter.mp hn).2

private theorem three_four_outside_printed_cases : OutsidePrintedCases 3 4 := by
  unfold OutsidePrintedCases
  decide

/-- Counterexample to Conjecture 5.3(vi) at the admissible pair `(3, 4)` and bound 2. -/
theorem result : ¬ claim := by
  intro hclaim
  obtain ⟨m, start, period, hm, hleast, htail, hcount⟩ :=
    hclaim 3 4 three_four_outside_printed_cases 2
  exact (not_lt_of_ge (zeroCount_le_two m start period hm hleast htail)) hcount

end D5.S3.Arith.Pisano.BenfieldLippardPisanoInfiniteRangeRefutation
