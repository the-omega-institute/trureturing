/- GID: D5/S3/Arith/Mersenne/BernoulliDenominator
   generality: G
   mirror-B: D5/B/S3/Arith/Mersenne/BernoulliDenominator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.NumberTheory.Bernoulli]
   utility: none
   digest: Divisibility, equality and order of Bernoulli denominators against 2(2^n - 1). -/
import D5.S3.Arith.McKeanTodaPrimes.Result
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three times the denominator of the Bernoulli number `B_n` is compared with
`2 * (2 ^ n - 1)`. Divisibility is decided by the prime `3`; equality and order are
decided by a size estimate obtained by pairing complementary divisors. -/

set_option autoImplicit false

namespace D5.S3.Arith.Mersenne.BernoulliDenominator

open Finset
open D5.S3.Arith.McKeanTodaPrimes.Result

/-- A product of selected primes divides `N` as soon as each selected prime does. -/
private theorem prod_dvd {m N : ℕ}
    (h : ∀ p, p.Prime → p - 1 ∣ 2 * m → p ∣ N) :
    ∏ p ∈ denominatorPrimes (2 * m), p ∣ N :=
  Finset.prod_primes_dvd N (fun _ hp => (mem_filter.mp hp).2.1.prime)
    (fun p hp => h p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)

private theorem prime_dvd_twice {m p : ℕ} (hp : p.Prime) (hd : p - 1 ∣ 2 * m) :
    p ∣ 2 * (2 ^ (2 * m) - 1) := by
  rcases eq_or_ne p 2 with rfl | h2
  · exact dvd_mul_right _ _
  · apply dvd_mul_of_dvd_right
    have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr h2.symm
    have hf : 2 ^ (p - 1) ≡ 1 [MOD p] := by
      simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient hc
    obtain ⟨c, hc⟩ := hd
    have hpow : 2 ^ (2 * m) ≡ 1 [MOD p] := by
      simpa [hc, pow_mul] using hf.pow c
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hpow.symm

/-- Residues modulo nine: this is the exact point at which the prime `3` is decided. -/
private theorem pow_mod_nine (m : ℕ) :
    2 ^ (2 * m) % 9 = if m % 3 = 0 then 1 else if m % 3 = 1 then 4 else 7 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hr : m % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, Nat.mul_mod, ih, Nat.add_mod]
    interval_cases m % 3 <;> rfl

/-- The divisors of `m` whose square is at most `m`. -/
private def smallDivisors (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun e => e * e ≤ m

/-- Every divisor is a small divisor `e` or its complement `m / e`; pairing the two factors
bounds the product over all divisors by one power of `6 * m + 3`. -/
private theorem pairing {m : ℕ} (hm : 0 < m) :
    ∏ e ∈ m.divisors, (2 * e + 1) ≤ (6 * m + 3) ^ (smallDivisors m).card := by
  have hsub : m.divisors ⊆ smallDivisors m ∪ (smallDivisors m).image (m / ·) := by
    intro d hd
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mul_pos_right hm
    have hcpos : 0 < c := Nat.pos_of_mul_pos_left hm
    rw [mem_union, mem_image]
    rcases le_total d c with h | h
    · exact Or.inl (mem_filter.mpr ⟨hd, Nat.mul_le_mul_left d h⟩)
    · exact Or.inr ⟨c, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left c d, hm.ne'⟩,
        Nat.mul_le_mul_right c h⟩, Nat.mul_div_cancel _ hcpos⟩
  have hinj : Set.InjOn (m / ·) (smallDivisors m : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp ha).1)
    have hb' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp hb).1)
    change m / a = m / b at hab
    rw [hab] at ha'
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (hb'.symm ▸ hm))
      (ha'.trans hb'.symm)
  calc ∏ e ∈ m.divisors, (2 * e + 1)
      ≤ ∏ e ∈ smallDivisors m ∪ (smallDivisors m).image (m / ·), (2 * e + 1) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun _ _ _ => by omega
    _ ≤ (∏ e ∈ smallDivisors m, (2 * e + 1)) *
          ∏ e ∈ (smallDivisors m).image (m / ·), (2 * e + 1) := by
        rw [← Finset.prod_union_inter]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => by omega)
    _ = ∏ e ∈ smallDivisors m, (2 * e + 1) * (2 * (m / e) + 1) := by
        rw [Finset.prod_image hinj, ← Finset.prod_mul_distrib]
    _ ≤ (6 * m + 3) ^ (smallDivisors m).card := by
        apply Finset.prod_le_pow_card
        intro e he
        obtain ⟨c, rfl⟩ := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
        have he1 : 1 ≤ e := Nat.pos_of_mul_pos_right hm
        have hc1 : 1 ≤ c := Nat.pos_of_mul_pos_left hm
        rw [Nat.mul_div_cancel_left c he1]
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le he1
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hc1
        nlinarith [Nat.zero_le (a * b)]

private theorem sqrt_growth {t : ℕ} (ht : 5 ≤ t) : 6 * (t + 1) ^ 2 ≤ 2 ^ (2 * t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [show 2 * (t + 1) - 1 = (2 * t - 1) + 2 by omega, pow_add]
    nlinarith

private theorem size_bound {m : ℕ} (hm : 7 ≤ m) :
    (6 * m + 3) ^ (smallDivisors m).card < 2 ^ (2 * m - 2) := by
  have hcard : (smallDivisors m).card ≤ Nat.sqrt m := by
    refine (card_le_card (t := Icc 1 (Nat.sqrt m)) fun e he => ?_).trans (by simp)
    obtain ⟨hd, hs⟩ := mem_filter.mp he
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_sqrt.mpr hs⟩
  have hlow : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have hhigh : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  rcases lt_or_ge (Nat.sqrt m) 5 with h | ht
  · rcases eq_or_ne m 9 with rfl | h9
    · decide
    · refine (Nat.pow_le_pow_right (by omega) hcard).trans_lt ?_
      clear hcard
      generalize Nat.sqrt m = t at *
      have ht2 : 2 ≤ t := by nlinarith
      interval_cases t <;> interval_cases m <;> first | exact absurd rfl h9 | decide
  · have hbase : 6 * m + 3 ≤ 2 ^ (2 * Nat.sqrt m - 1) := by
      refine le_trans ?_ (sqrt_growth ht)
      nlinarith
    calc (6 * m + 3) ^ (smallDivisors m).card ≤ (6 * m + 3) ^ Nat.sqrt m :=
          Nat.pow_le_pow_right (by omega) hcard
      _ ≤ (2 ^ (2 * Nat.sqrt m - 1)) ^ Nat.sqrt m := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((2 * Nat.sqrt m - 1) * Nat.sqrt m) := (pow_mul _ _ _).symm
      _ < 2 ^ (2 * m - 2) := by
        apply Nat.pow_lt_pow_right (by decide)
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ht
        rw [hu] at hlow ⊢
        rw [show 2 * (5 + u) - 1 = 9 + 2 * u by omega]
        have : (9 + 2 * u) * (5 + u) + 2 < 2 * m := by nlinarith
        omega

/-- For `m ≥ 7` the selected primes multiply to less than two thirds of `4 ^ m - 1`. -/
private theorem prod_small {m : ℕ} (hm : 7 ≤ m) :
    3 * ∏ p ∈ denominatorPrimes (2 * m), p < 2 * (2 ^ (2 * m) - 1) := by
  set P := ∏ e ∈ m.divisors, (2 * e + 1) with hP
  have hsub : denominatorPrimes (2 * m) ⊆ insert 2 (m.divisors.image fun e => 2 * e + 1) := by
    intro p hp
    obtain ⟨hprime, hd⟩ := (mem_filter.mp hp).2
    rw [mem_insert, mem_image]
    rcases hprime.eq_two_or_odd' with h | ⟨e, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨e, Nat.mem_divisors.mpr ⟨?_, by omega⟩, rfl⟩
      exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by decide) (by simpa using hd)
  have hprod : ∏ p ∈ denominatorPrimes (2 * m), p ≤ 2 * P := by
    calc _ ≤ ∏ p ∈ insert 2 (m.divisors.image fun e => 2 * e + 1), p := by
          apply Finset.prod_le_prod_of_subset_of_one_le hsub
          intro p hp _
          rw [mem_insert, mem_image] at hp
          rcases hp with rfl | ⟨e, _, rfl⟩ <;> omega
      _ = 2 * P := by
          rw [prod_insert, prod_image]
          · intro a _ b _ h
            simpa using h
          · rw [mem_image]
            rintro ⟨e, _, h⟩
            omega
  have hlt : P < 2 ^ (2 * m - 2) := (pairing (by omega)).trans_lt (size_bound hm)
  have hpow : 2 ^ (2 * m) = 2 ^ (2 * m - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
    congr 1
    omega
  omega

/-- For every `n`, the denominator of `B_n` divides `2 * (2 ^ n - 1)`. Three times the denominator
divides that number exactly when `6 ∣ n`, equals it exactly for `n = 6` and `n = 12`, and exceeds
it exactly for `n = 0`, `n = 1`, `n = 2` and `n = 4`. -/
theorem bernoulli_den_dvd_twice_mersenne (n : ℕ) :
    (bernoulli n).den ∣ 2 * (2 ^ n - 1) ∧
      (3 * (bernoulli n).den ∣ 2 * (2 ^ n - 1) ↔ 6 ∣ n) ∧
      (3 * (bernoulli n).den = 2 * (2 ^ n - 1) ↔ n = 6 ∨ n = 12) ∧
      (2 * (2 ^ n - 1) < 3 * (bernoulli n).den ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  swap
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hden : (bernoulli (2 * 0 + 1)).den = 2 := by norm_num [bernoulli_one]
      rw [hden]
      decide
    · have hden : (bernoulli (2 * m + 1)).den = 1 := by
        rw [bernoulli_eq_zero_of_odd (odd_two_mul_add_one m) (by omega)]
        rfl
      have hthree : 2 ^ (2 * m + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        simp
      have hlarge : 2 ^ 3 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hden]
      refine ⟨one_dvd _, ?_, ?_, ?_⟩ <;> omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hden : (bernoulli (2 * m)).den = ∏ p ∈ denominatorPrimes (2 * m), p :=
    denominatorFormula m hm
  have hnine := pow_mod_nine m
  have hthree : 2 ^ (2 * m) % 3 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (show 3 ∣ 9 by decide), hnine]
    split_ifs <;> rfl
  obtain ⟨A, hA⟩ : 3 ∣ 2 * (2 ^ (2 * m) - 1) := by omega
  have hall : ∀ p, p.Prime → p - 1 ∣ 2 * m → p ∣ 3 * A := fun p hp hd =>
    hA ▸ prime_dvd_twice hp hd
  have hdvd : (bernoulli (2 * m)).den ∣ A ↔ 6 ∣ 2 * m := by
    rw [hden]
    constructor
    · intro h
      have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      have h3 : 3 ∣ A := (Finset.dvd_prod_of_mem (fun p => p)
        (mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_three, dvd_mul_right 2 m⟩)).trans h
      split_ifs at hnine <;> omega
    · intro h
      rw [ite_eq_left (by omega)] at hnine
      refine prod_dvd fun p hp hd => ?_
      rcases eq_or_ne p 3 with rfl | h3
      · omega
      · exact (Nat.Coprime.dvd_mul_left
          ((Nat.coprime_primes hp Nat.prime_three).mpr h3)).mp (hall p hp hd)
  rw [hA]
  refine ⟨hden ▸ prod_dvd hall, (Nat.mul_dvd_mul_iff_left (by decide)).trans hdvd, ?_⟩
  rw [hden]
  rcases lt_or_ge m 7 with h | h
  · obtain ⟨D, hD, hsmall⟩ : ∃ D, ∏ p ∈ denominatorPrimes (2 * m), p = D ∧
        (m = 1 ∧ D = 6 ∨ m = 2 ∧ D = 30 ∨ m = 3 ∧ D = 42 ∨ m = 4 ∧ D = 30 ∨
          m = 5 ∧ D = 66 ∨ m = 6 ∧ D = 2730) := by
      refine ⟨_, rfl, ?_⟩
      interval_cases m <;> decide +kernel
    rw [hD]
    rcases hsmall with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> omega
  · have := prod_small h
    constructor <;> omega

end D5.S3.Arith.Mersenne.BernoulliDenominator
