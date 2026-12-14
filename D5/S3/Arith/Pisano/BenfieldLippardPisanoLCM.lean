/- GID: D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM
   generality: I
   mirror-B: D5/B/S3/Arith/Pisano/BenfieldLippardPisanoLCM
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: K-Fibonacci ranks and periods under lcm, with a 2-adic criterion for a single zero per combined period -/

import D5.S1.Recurrence.LucasCompanion
import D5.S3.Arith.Pisano.BenfieldLippardPisanoInfiniteRangeRefutation
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Factorization.Basic

/-! Rank, least period and zero counts for the K-Fibonacci recurrence. -/

set_option autoImplicit false

namespace D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM

open D5.S1.Recurrence.LucasEvenDescent
open D5.S1.Recurrence.LucasCompanion
open BenfieldLippardPisanoInfiniteRangeRefutation (fib TailPeriod zeroCount)
open scoped Matrix

/-- The rank of apparition for the K-Fibonacci recurrence modulo m. -/
noncomputable def rank (K : ℤ) (m : ℕ) : ℕ := entryPoint (K : ZMod m) (-1)

/-- The period of the K-Fibonacci recurrence modulo m. -/
noncomputable def period (K : ℤ) (m : ℕ) : ℕ := matrixPeriod (K : ZMod m) (-1)

/-- The literal zero count in the first period block starting at index zero. -/
noncomputable def omegaCount (K : ℤ) (m : ℕ) : ℕ := zeroCount K 1 m 0 (period K m)

private theorem fib_cast_eq_lucas (K : ℤ) (m : ℕ) :
    ∀ j : ℕ, (fib K 1 j : ZMod m) = lucasU (K : ZMod m) (-1) j
  | 0 => by simpa [fib] using (lucas_recurrence (K : ZMod m) (-1)).1.symm
  | 1 => by simpa [fib] using (lucas_recurrence (K : ZMod m) (-1)).2.1.symm
  | j + 2 => by
    rw [fib, Int.cast_add, Int.cast_mul, Int.cast_mul, fib_cast_eq_lucas K m (j + 1),
      fib_cast_eq_lucas K m j]
    simpa using ((lucas_recurrence (K : ZMod m) (-1)).2.2 (j : ℤ)).symm

private theorem zero_iff_rank_dvd (K : ℤ) (m j : ℕ) :
    (fib K 1 j : ZMod m) = 0 ↔ rank K m ∣ j := by
  rw [fib_cast_eq_lucas, lucas_eq_zero_iff_entry_dvd, Int.natCast_dvd_natCast]
  rfl

private theorem tailPeriod_iff_period_dvd (K : ℤ) (m t : ℕ) :
    TailPeriod K 1 m 0 t ↔ period K m ∣ t := by
  let p : ZMod m := K
  let q : (ZMod m)ˣ := -1
  change (∀ j : ℕ, 0 ≤ j → (fib K 1 (j + t) : ZMod m) = (fib K 1 j : ZMod m)) ↔ _
  simp only [fib_cast_eq_lucas, Nat.zero_le, forall_const, Nat.cast_add]
  rw [period, ← Int.natCast_dvd_natCast, ← companion_zpow_eq_one_iff]
  change (∀ j : ℕ, lucasU p q ((j : ℤ) + t) = lucasU p q j) ↔
    companion p q ^ (t : ℤ) = 1
  constructor
  · intro h
    have hz : lucasU p q (t : ℤ) = 0 := by
      simpa [(lucas_recurrence p q).1] using h 0
    have ho : lucasU p q ((t : ℤ) + 1) = 1 := by
      simpa [add_comm, (lucas_recurrence p q).2.1] using h 1
    have hs := companion_power_shape p q (t : ℤ)
    change (↑(companion p q ^ (t : ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod m)) = _ at hs
    apply Units.ext
    rw [hs, hz, ho]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h j
    unfold lucasU
    rw [zpow_add, h, mul_one]

/-- The rank is the least positive zero index and the period is the least positive shift
preserving the recurrence modulo any positive modulus. -/
theorem rank_period_spec (K : ℤ) {m : ℕ} (hm : 0 < m) :
    IsLeast {j : ℕ | 0 < j ∧ (fib K 1 j : ZMod m) = 0} (rank K m) ∧
      IsLeast {t : ℕ | 0 < t ∧ TailPeriod K 1 m 0 t} (period K m) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hrank : 0 < rank K m := (entry_point_spec (K : ZMod m) (-1)).1
  have hperiod := matrixPeriod_zmod_pos m hm (K : ZMod m) (-1)
  exact ⟨⟨⟨hrank, (zero_iff_rank_dvd K m _).mpr (dvd_refl _)⟩,
    fun _ hj => Nat.le_of_dvd hj.1 ((zero_iff_rank_dvd K m _).mp hj.2)⟩,
    ⟨⟨hperiod, (tailPeriod_iff_period_dvd K m _).mpr (dvd_refl _)⟩,
    fun _ ht => Nat.le_of_dvd ht.1 ((tailPeriod_iff_period_dvd K m _).mp ht.2)⟩⟩

private theorem lcm_cast_eq_iff (x y : ℤ) (m n : ℕ) :
    (x : ZMod (m.lcm n)) = (y : ZMod (m.lcm n)) ↔
      (x : ZMod m) = (y : ZMod m) ∧ (x : ZMod n) = (y : ZMod n) := by
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- Taking the least common multiple of two moduli takes the least common multiple
of their ranks and of their periods. The two moduli may have common factors. -/
theorem rank_period_lcm (K : ℤ) (m n : ℕ) :
    rank K (m.lcm n) = (rank K m).lcm (rank K n) ∧
      period K (m.lcm n) = (period K m).lcm (period K n) := by
  constructor
  · have h (j : ℕ) : rank K (m.lcm n) ∣ j ↔ (rank K m).lcm (rank K n) ∣ j := by
      rw [← zero_iff_rank_dvd, ← Int.cast_zero (R := ZMod (m.lcm n)), lcm_cast_eq_iff,
        Int.cast_zero, Int.cast_zero, zero_iff_rank_dvd, zero_iff_rank_dvd, ← Nat.lcm_dvd_iff]
    exact Nat.dvd_antisymm ((h _).mpr (dvd_refl _)) ((h _).mp (dvd_refl _))
  · have h (t : ℕ) : TailPeriod K 1 (m.lcm n) 0 t ↔
        TailPeriod K 1 m 0 t ∧ TailPeriod K 1 n 0 t := by
      simp only [TailPeriod, lcm_cast_eq_iff, imp_and, forall_and]
    have hdiv (t : ℕ) : period K (m.lcm n) ∣ t ↔ (period K m).lcm (period K n) ∣ t := by
      rw [← tailPeriod_iff_period_dvd, h, tailPeriod_iff_period_dvd,
        tailPeriod_iff_period_dvd, ← Nat.lcm_dvd_iff]
    exact Nat.dvd_antisymm ((hdiv _).mpr (dvd_refl _)) ((hdiv _).mp (dvd_refl _))

private theorem rank_dvd_period (K : ℤ) {m : ℕ} (hm : 0 < m) : rank K m ∣ period K m := by
  apply (zero_iff_rank_dvd K m _).mp
  simpa [fib] using (rank_period_spec K hm).2.1.2 0 (Nat.zero_le _)

/-- The zero count is the period divided by the rank, since the zero indices
are exactly the multiples of the rank. -/
theorem omegaCount_eq_div (K : ℤ) {m : ℕ} (hm : 0 < m) :
    omegaCount K m = period K m / rank K m := by
  rw [omegaCount, zeroCount, Nat.zero_add, Nat.Ico_zero_eq_range]
  simp_rw [zero_iff_rank_dvd, ← Nat.modEq_zero_iff_dvd, ← Nat.count_eq_card_filter_range]
  rw [Nat.count_modEq_card _ (rank_period_spec K hm).1.1.1,
    Nat.mod_eq_zero_of_dvd (rank_dvd_period K hm)]
  simp

/-- When the first modulus has one zero per period, the combined zero count is
the lcm of the first rank and the second period, divided by the lcm of the ranks. -/
theorem omegaCount_lcm_eq (K : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hOne : omegaCount K m = 1) :
    omegaCount K (m.lcm n) =
      (rank K m).lcm (omegaCount K n * rank K n) / (rank K m).lcm (rank K n) := by
  have period_eq (j : ℕ) (hj : 0 < j) : period K j = omegaCount K j * rank K j := by
    rw [omegaCount_eq_div K hj, Nat.div_mul_cancel (rank_dvd_period K hj)]
  obtain ⟨hrank, hperiod⟩ := rank_period_lcm K m n
  rw [omegaCount_eq_div K (Nat.lcm_pos hm hn), hrank, hperiod, period_eq m hm,
    period_eq n hn, hOne, one_mul]

/-- The answer to Benfield–Lippard Question 4.32. With one zero for the first
modulus and two or four for the second, the combined count is one exactly when
the first rank supplies the full power of two in the second period. -/
theorem omegaCount_lcm_eq_one_iff (K : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hOne : omegaCount K m = 1) (hw : omegaCount K n = 2 ∨ omegaCount K n = 4) :
    omegaCount K (m.lcm n) = 1 ↔
      (rank K n).factorization 2 + (omegaCount K n).factorization 2 ≤
        (rank K m).factorization 2 := by
  have ha := (rank_period_spec K hm).1.1.1
  have hb := (rank_period_spec K hn).1.1.1
  let w := omegaCount K n
  change w = 2 ∨ w = 4 at hw
  have hw0 : w ≠ 0 := by rcases hw with h | h <;> simp [h]
  have hab : (rank K m).lcm (rank K n) ∣ (rank K m).lcm (w * rank K n) :=
    Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ((dvd_mul_left _ _).trans (Nat.dvd_lcm_right _ _))
  rw [omegaCount_lcm_eq K hm hn hOne, Nat.div_eq_iff_eq_mul_left (Nat.lcm_pos ha hb) hab,
    one_mul]
  have hLcm : (rank K m).lcm (w * rank K n) = (rank K m).lcm (rank K n) ↔
      w * rank K n ∣ (rank K m).lcm (rank K n) :=
    ⟨fun h => h ▸ Nat.dvd_lcm_right _ _,
      fun h => Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) h) hab⟩
  rw [hLcm, ← Nat.factorization_le_iff_dvd (mul_ne_zero hw0 hb.ne')
    (Nat.lcm_pos ha hb).ne', Nat.factorization_mul hw0 hb.ne', Nat.factorization_lcm ha.ne' hb.ne']
  change (∀ p, w.factorization p + (rank K n).factorization p ≤
    max ((rank K m).factorization p) ((rank K n).factorization p)) ↔
      (rank K n).factorization 2 + w.factorization 2 ≤ (rank K m).factorization 2
  obtain ⟨e, he, hwPow⟩ : ∃ e : ℕ, 0 < e ∧ w = 2 ^ e := by
    rcases hw with h | h
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  rw [hwPow, Nat.prime_two.factorization_pow]
  constructor
  · intro h
    have hTwo : e + (rank K n).factorization 2 ≤
        max ((rank K m).factorization 2) ((rank K n).factorization 2) := by
      simpa only [Finsupp.single_eq_same] using h 2
    rw [Finsupp.single_eq_same]
    omega
  · intro h p
    rcases eq_or_ne p 2 with rfl | hp
    · exact le_trans (by simpa only [add_comm] using h) (le_max_left _ _)
    · simpa only [Finsupp.single_eq_of_ne hp, zero_add] using
        (le_max_right ((rank K m).factorization p) ((rank K n).factorization p))

end D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM
