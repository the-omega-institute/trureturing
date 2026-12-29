/- GID: D5/S3/Combinatorics/TwoColorPartition/JirattikansakulConjectureSeven
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TwoColorPartition/JirattikansakulConjectureSeven
   mirror-E: none(waiver:external-partition-conjecture)
   anchors: [mathlib/module/Mathlib.NumberTheory.ArithmeticFunction.Misc,mathlib/module/Mathlib.Data.Nat.Sqrt]
   utility: none
   digest: Parity of the Zagier fixed points cancels the square-shifted divisor sum. -/

import D5.S3.Combinatorics.TwoColorPartition.OmegaZagierCount
import D5.S3.Combinatorics.Partitions.DeWittKeith.PartitionPairing
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Sqrt

/-! The square-shifted divisor sum at (16n+6) and the parity of Zagier fixed points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven

open Finset
open OmegaZagierCount.ShiftedDivisorBridge
open OmegaOddModFour.TwoColorCount (Triple)

private def shifts (N : ℕ) : Finset ℕ :=
  (range N).filter fun k => 0 < k ∧ k ^ 2 < N

private def oddShifts (N : ℕ) : Finset ℕ := (shifts N).filter fun k => k % 2 = 1
private def evenShifts (N : ℕ) : Finset ℕ := (shifts N).filter fun k => ¬ k % 2 = 1

private lemma mem_shifts {N k : ℕ} : k ∈ shifts N ↔ 0 < k ∧ k ^ 2 < N := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) k
  simp only [shifts, mem_filter, mem_range]
  omega

private lemma mem_oddShifts {N k : ℕ} :
    k ∈ oddShifts N ↔ 0 < k ∧ k ^ 2 < N ∧ k % 2 = 1 := by
  simp only [oddShifts, mem_filter, mem_shifts, and_assoc]

private lemma oddResidual {N k : ℕ} (hN : N % 8 = 6) (hk : k ∈ oddShifts N) :
    (N - k ^ 2) % 8 = 5 := by
  obtain ⟨_, hlt, ho⟩ := mem_oddShifts.mp hk
  have hs := OmegaOddModFour.TwoColorCount.oddSq8 (k : ℤ) (by omega)
  have hk8 : k ^ 2 % 8 = 1 := by exact_mod_cast hs
  have he := Nat.sub_add_cancel hlt.le
  omega

private lemma not_square_of_mod_eight_five {m : ℕ} (hm : m % 8 = 5) (b : ℕ) :
    b ^ 2 ≠ m := by
  intro h
  rw [← h, pow_two, Nat.mul_mod b b 8] at hm
  have hbound : b % 8 < 8 := Nat.mod_lt b (by decide)
  interval_cases (b % 8) <;> norm_num at hm

private def strictPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  m.divisorsAntidiagonal.filter fun p => p.2 < p.1

private lemma mem_ordered (N : ℤ) (a d k : ℤ) :
    (a, d, k) ∈ ordered N ↔
      (0 < a ∧ 0 < d ∧ 0 < k ∧ a % 2 = 1 ∧ d % 2 = 1 ∧ k % 2 = 1 ∧
        a * d + k ^ 2 = N) ∧ a < d := by
  rw [ordered, mem_filter, memSol]
  rfl

private lemma oddPairsCard (N : ℕ) (hN : N % 8 = 6) :
    ((oddShifts N).sigma fun k => strictPairs (N - k ^ 2)).card =
      (ordered (N : ℤ)).card := by
  classical
  refine card_bij'
    (fun p _ => ((p.2.2 : ℤ), (p.2.1 : ℤ), (p.1 : ℤ)))
    (fun (p : Triple) _ => ⟨p.2.2.toNat, p.2.1.toNat, p.1.toNat⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, d, a⟩ hp
    simp only [mem_sigma, strictPairs, mem_filter, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨hk, ⟨hmul, hne⟩, had⟩ := hp
    obtain ⟨hkp, hks, hko⟩ := mem_oddShifts.mp hk
    change d * a = N - k ^ 2 at hmul
    change a < d at had
    have hprod : d * a ≠ 0 := hmul.symm ▸ hne
    have hpos := mul_ne_zero_iff.mp hprod
    have hdpos : 0 < d := Nat.pos_of_ne_zero hpos.1
    have hapos : 0 < a := Nat.pos_of_ne_zero hpos.2
    have he : a * d + k ^ 2 = N := by
      rw [mul_comm a d]
      omega
    have hm := oddResidual hN hk
    have hom : (d * a) % 2 = 1 := by omega
    rw [Nat.mul_mod d a 2] at hom
    have hd : d % 2 = 1 := by
      by_contra h
      simp [show d % 2 = 0 by omega] at hom
    have ha : a % 2 = 1 := by simpa [hd] using hom
    change ((a : ℤ), (d : ℤ), (k : ℤ)) ∈ ordered (N : ℤ)
    exact (mem_ordered _ _ _ _).mpr
      ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by exact_mod_cast he⟩,
        by omega⟩
  · rintro ⟨a, d, k⟩ hp
    change (a, d, k) ∈ ordered (N : ℤ) at hp
    obtain ⟨⟨ha, hd, hk, _, _, hko, he⟩, had⟩ := (mem_ordered _ _ _ _).mp hp
    have hp : 0 < a * d := mul_pos ha hd
    have hks : k.toNat ^ 2 < N := by
      have h : (k.toNat : ℤ) ^ 2 < (N : ℤ) := by
        rw [Int.toNat_of_nonneg hk.le]
        omega
      exact_mod_cast h
    have hsum : a.toNat * d.toNat + k.toNat ^ 2 = N := by
      have h : (a.toNat : ℤ) * (d.toNat : ℤ) + (k.toNat : ℤ) ^ 2 = (N : ℤ) := by
        simpa only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le,
          Int.toNat_of_nonneg hk.le] using he
      exact_mod_cast h
    change (⟨k.toNat, d.toNat, a.toNat⟩ : Sigma fun _ : ℕ => ℕ × ℕ) ∈
      (oddShifts N).sigma (fun k => strictPairs (N - k ^ 2))
    have hkmem : k.toNat ∈ oddShifts N :=
      mem_oddShifts.mpr ⟨by omega, hks, by omega⟩
    refine mem_sigma.mpr ⟨hkmem, ?_⟩
    change (d.toNat, a.toNat) ∈ strictPairs (N - k.toNat ^ 2)
    unfold strictPairs
    refine mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, by omega⟩, ?_⟩
    · change d.toNat * a.toNat = N - k.toNat ^ 2
      rw [mul_comm d.toNat a.toNat]
      omega
    · change a.toNat < d.toNat
      omega
  · rintro ⟨k, d, a⟩ _
    simp
  · rintro ⟨a, d, k⟩ hp
    change (a, d, k) ∈ ordered (N : ℤ) at hp
    obtain ⟨⟨ha, hd, hk, _, _, _, _⟩, _⟩ := (mem_ordered _ _ _ _).mp hp
    simp only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hk.le]

private lemma oddShiftSum (N : ℕ) (hN : N % 8 = 6) :
    (∑ k ∈ oddShifts N, (N - k ^ 2).divisors.card) = 2 * (ordered (N : ℤ)).card := by
  rw [← oddPairsCard N hN, card_sigma, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h := D5.S3.Combinatorics.Partitions.DeWittKeith.two_mul_card_factorPair (N - k ^ 2)
    (not_square_of_mod_eight_five (oddResidual hN hk))
  rw [Fintype.card_coe] at h
  exact h.symm

private def halfShift (N k : ℕ) : ℕ := (N - k ^ 2) / 2
private def squareShifts (N : ℕ) : Finset ℕ :=
  (evenShifts N).filter fun k => (halfShift N k).sqrt ^ 2 = halfShift N k

private lemma evenShiftFacts {N k : ℕ} (hN : N % 8 = 6) (hk : k ∈ evenShifts N) :
    0 < k ∧ k % 2 = 0 ∧ k ^ 2 < N ∧
      N - k ^ 2 = 2 * halfShift N k ∧ (halfShift N k) % 2 = 1 := by
  rw [evenShifts, mem_filter] at hk
  obtain ⟨hk, hne⟩ := hk
  obtain ⟨hp, hlt⟩ := mem_shifts.mp hk
  have hke : k % 2 = 0 := by omega
  have hsq : k ^ 2 % 4 = 0 := by
    rw [pow_two, Nat.mul_mod k k 4]
    have h : k % 4 = 0 ∨ k % 4 = 2 := by omega
    rcases h with h | h <;> simp [h]
  have he := Nat.sub_add_cancel hlt.le
  have hm : (N - k ^ 2) % 4 = 2 := by omega
  exact ⟨hp, hke, hlt, by unfold halfShift; omega, by unfold halfShift; omega⟩

private lemma divisorCardParity {m : ℕ} (hm : m ≠ 0) :
    (m.divisors.card : ZMod 2) =
      ((if m.sqrt ^ 2 = m then 1 else 0 : ℕ) : ZMod 2) := by
  classical
  have h := fixedParity m.divisorsAntidiagonal Prod.swap (fun p => p.1 = p.2) (by
    rintro ⟨a, b⟩ hp
    refine ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hp, rfl, ?_⟩
    constructor
    · intro he
      exact (congrArg Prod.fst he).symm
    · intro he
      change a = b at he
      subst b
      rfl)
  have hcard : m.divisorsAntidiagonal.card = m.divisors.card := by
    rw [← Nat.map_div_right_divisors, card_map]
  rw [hcard] at h
  have hdiag : (m.divisorsAntidiagonal.filter fun p => p.1 = p.2) =
      if m.sqrt ^ 2 = m then {(m.sqrt, m.sqrt)} else ∅ := by
    ext ⟨a, b⟩
    by_cases hs : m.sqrt ^ 2 = m
    · rw [ite_eq_left hs]
      constructor
      · intro hp
        obtain ⟨hp, hab⟩ := mem_filter.mp hp
        change a = b at hab
        subst b
        have he : a ^ 2 = m := by
          simpa only [pow_two] using (Nat.mem_divisorsAntidiagonal.mp hp).1
        have ha : a = m.sqrt := by
          rw [← he, Nat.sqrt_eq']
        exact mem_singleton.mpr (by rw [ha])
      · intro hp
        rw [mem_singleton.mp hp]
        exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
          ⟨by simpa only [pow_two] using hs, hm⟩, rfl⟩
    · rw [ite_eq_right hs]
      constructor
      · intro hp
        obtain ⟨hp, hab⟩ := mem_filter.mp hp
        change a = b at hab
        subst b
        have he : a ^ 2 = m := by
          simpa only [pow_two] using (Nat.mem_divisorsAntidiagonal.mp hp).1
        exact (hs ((Nat.exists_mul_self' m).mp ⟨a, he⟩)).elim
      · simp
  rw [hdiag] at h
  by_cases hs : m.sqrt ^ 2 = m <;> simpa [hs] using h.symm

private lemma double_cast {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (2 : ZMod 4) * (a : ZMod 4) = 2 * (b : ZMod 4) := by
  have hmod := (ZMod.natCast_eq_natCast_iff' a b 2).mp h
  have h' := (ZMod.natCast_eq_natCast_iff' (2 * a) (2 * b) 4).mpr (by omega)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'

private lemma evenShiftSum (N : ℕ) (hN : N % 8 = 6) :
    ((∑ k ∈ evenShifts N, (N - k ^ 2).divisors.card : ℕ) : ZMod 4) =
      2 * ((squareShifts N).card : ZMod 4) := by
  rw [Nat.cast_sum]
  calc
    _ = ∑ k ∈ evenShifts N,
        (2 : ZMod 4) * (if (halfShift N k).sqrt ^ 2 = halfShift N k then 1 else 0) := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨_, _, _, he, ho⟩ := evenShiftFacts hN hk
      have hc : Nat.Coprime 2 (halfShift N k) :=
        Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)
      have hτ : (N - k ^ 2).divisors.card = 2 * (halfShift N k).divisors.card := by
        rw [he, hc.card_divisors_mul, show (2 : ℕ).divisors.card = 2 by decide]
      rw [hτ, Nat.cast_mul, Nat.cast_ofNat]
      have hm : halfShift N k ≠ 0 := by omega
      simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        double_cast (divisorCardParity hm)
    _ = _ := by rw [← mul_sum, sum_boole, squareShifts]

private lemma halfShift_of_diagonal {N : ℕ} {b z : ℤ} (hb : 0 < b) (hz : 0 < z)
    (he : 2 * b ^ 2 + 4 * z ^ 2 = (N : ℤ)) :
    0 < 2 * z.toNat ∧ (2 * z.toNat) ^ 2 < N ∧
      b.toNat ^ 2 = halfShift N (2 * z.toNat) := by
  have hcast : 2 * (b.toNat : ℤ) ^ 2 + (2 * (z.toNat : ℤ)) ^ 2 = (N : ℤ) := by
    rw [Int.toNat_of_nonneg hb.le, Int.toNat_of_nonneg hz.le]
    rw [show (2 * z) ^ 2 = 4 * z ^ 2 by ring]
    exact he
  have hnat : 2 * b.toNat ^ 2 + (2 * z.toNat) ^ 2 = N := by exact_mod_cast hcast
  have hbpos : 0 < b.toNat := by omega
  have hbsq := pow_pos hbpos 2
  refine ⟨by omega, by omega, ?_⟩
  unfold halfShift
  omega

private lemma squareShiftsCard (N : ℕ) (hN : N % 8 = 6) :
    (squareShifts N).card = (fixedC (N : ℤ)).card := by
  classical
  refine card_bij'
    (fun k _ => (((halfShift N k).sqrt : ℤ), ((halfShift N k).sqrt : ℤ),
      ((k / 2 : ℕ) : ℤ), ((k / 2 : ℕ) : ℤ)))
    (fun p _ => 2 * p.2.2.2.toNat) ?_ ?_ ?_ ?_
  · intro k hk
    rw [squareShifts, mem_filter] at hk
    obtain ⟨hke, hroot⟩ := hk
    obtain ⟨hkp, hkm, hks, he, hu⟩ := evenShiftFacts hN hke
    let b := (halfShift N k).sqrt
    let z := k / 2
    change b ^ 2 = halfShift N k at hroot
    have hbo : b % 2 = 1 := by
      by_contra hn
      have hz : b % 2 = 0 := by omega
      have hh := congrArg (fun a : ℕ => a % 2) hroot
      change b ^ 2 % 2 = halfShift N k % 2 at hh
      rw [pow_two, Nat.mul_mod b b 2, hz, hu] at hh
      norm_num at hh
    have hkp' : k = 2 * z := by unfold z; omega
    have hsplit := Nat.sub_add_cancel hks.le
    have hsum : 2 * b ^ 2 + k ^ 2 = N := by omega
    have he' : 2 * b ^ 2 + 4 * z ^ 2 = N := by
      rw [show 4 * z ^ 2 = (2 * z) ^ 2 by ring, ← hkp']
      exact hsum
    change ((b : ℤ), (b : ℤ), (z : ℤ), (z : ℤ)) ∈ fixedC (N : ℤ)
    exact (memC _ _ _ _ _).mpr
      ⟨by omega, by omega, by unfold z; omega, by exact_mod_cast he', rfl, rfl⟩
  · rintro ⟨b, x, y, z⟩ hp
    obtain ⟨hb, _, hz, he, _, _⟩ := (memC _ _ _ _ _).mp hp
    obtain ⟨hkp, hks, hroot⟩ := halfShift_of_diagonal hb hz he
    rw [squareShifts, mem_filter, evenShifts, mem_filter]
    refine ⟨⟨mem_shifts.mpr ⟨hkp, hks⟩, by omega⟩, ?_⟩
    exact (Nat.exists_mul_self' _).mp ⟨_, hroot⟩
  · intro k hk
    rw [squareShifts, mem_filter] at hk
    have h := (evenShiftFacts hN hk.1).2.1
    change 2 * ((↑(k / 2) : ℤ).toNat) = k
    rw [Int.toNat_natCast]
    omega
  · rintro ⟨b, x, y, z⟩ hp
    obtain ⟨hb, _, hz, he, hx, hy⟩ := (memC _ _ _ _ _).mp hp
    subst x
    subst y
    have hroot := (halfShift_of_diagonal hb hz he).2.2
    have hs : (halfShift N (2 * z.toNat)).sqrt = b.toNat := by
      rw [← hroot, Nat.sqrt_eq']
    have hhalf : (2 * z.toNat) / 2 = z.toNat := by omega
    change (((halfShift N (2 * z.toNat)).sqrt : ℤ),
      ((halfShift N (2 * z.toNat)).sqrt : ℤ),
      (((2 * z.toNat) / 2 : ℕ) : ℤ), (((2 * z.toNat) / 2 : ℕ) : ℤ)) = (b, b, z, z)
    simp only [hs, hhalf, Int.toNat_of_nonneg hb.le, Int.toNat_of_nonneg hz.le]

private lemma shiftedDivisorSum_mod_four {N : ℕ} (hN : N % 8 = 6) :
    (∑ k ∈ shifts N, (N - k ^ 2).divisors.card) % 4 = 0 := by
  have hN' : (N : ℤ) % 8 = 6 := by
    simpa only [Int.natCast_mod, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℤ)) hN
  have hparity : ((ordered (N : ℤ)).card : ZMod 2) = ((fixedC (N : ℤ)).card : ZMod 2) := by
    rw [orderCard _ hN', poolParity _ hN']
  have hsplit :
      (∑ k ∈ oddShifts N, (N - k ^ 2).divisors.card) +
        (∑ k ∈ evenShifts N, (N - k ^ 2).divisors.card) =
        ∑ k ∈ shifts N, (N - k ^ 2).divisors.card :=
    sum_filter_add_sum_filter_not (shifts N) (fun k => k % 2 = 1) _
  have hzero : ((∑ k ∈ shifts N, (N - k ^ 2).divisors.card : ℕ) : ZMod 4) = 0 := by
    rw [← hsplit, Nat.cast_add, oddShiftSum N hN, Nat.cast_mul, Nat.cast_ofNat,
      double_cast hparity, evenShiftSum N hN, squareShiftsCard N hN]
    rw [← add_mul, show (2 : ZMod 4) + 2 = 0 by decide, zero_mul]
  exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero)

/-- Conjecture 7 of Jirattikansakul et al., arXiv:2604.25394v1.
The sum counts positive divisors over the positive square shifts strictly below `16 * n + 6`. -/
theorem conjecture_seven (n : ℕ) :
    let N := 16 * n + 6
    (∑ k ∈ (range N).filter (fun k => 0 < k ∧ k ^ 2 < N), (N - k ^ 2).divisors.card) % 4 = 0 := by
  exact shiftedDivisorSum_mod_four (N := 16 * n + 6) (by omega)

end D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven
