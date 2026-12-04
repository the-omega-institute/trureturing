/- GID: D5/S3/Combinatorics/IntegerTilings/PowerSignatures
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/PowerSignatures
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Express the integer tiling criterion for powers of two in terms of exponent gaps. -/
import D5.S3.Combinatorics.IntegerTilings.IntegerSignature
import D5.S3.Combinatorics.IntegerTilings.ExactSignatureCount
import Mathlib.Data.Nat.Dist
import Mathlib.NumberTheory.Multiplicity

namespace BKT

open Finset ExactSignatureCount
open D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile (Tiles)
open scoped Sym2

def power (i : ℕ) : ℤ := 2 ^ i

theorem power_strictMono : StrictMono power := by
  intro a b hab
  have h := Nat.pow_lt_pow_right (show 1 < 2 by decide) hab
  change (2 : ℤ) ^ a < (2 : ℤ) ^ b
  exact_mod_cast h

def powers (E : Finset ℕ) : Finset ℤ := E.image power

@[simp] theorem powers_card (E : Finset ℕ) : (powers E).card = E.card :=
  card_image_of_injective E power_strictMono.injective

def powerDepth (k t : ℕ) (p : Primes k) : ℕ :=
  ((2 : ℕ) ^ t - 1).factorization p

def bktLabel {σ : Type*} (labels : ℕ → σ) : Sym2 ℕ → σ :=
  Sym2.lift ⟨fun a b ↦ labels (Nat.dist a b), fun a b ↦ congrArg labels (Nat.dist_comm a b)⟩

theorem power_diff_label {k i j : ℕ} (hk : k % 2 = 1) :
    intLabel k (power i) (power j) = powerDepth k (Nat.dist i j) := by
  have order (a b : ℕ) (h : a ≤ b) :
      (power b - power a).natAbs = 2 ^ a * (2 ^ (b - a) - 1) := by
    have hpow : (1 : ℕ) ≤ 2 ^ (b - a) := Nat.one_le_pow _ _ (by decide)
    have hcast : power b - power a = ((2 ^ a * (2 ^ (b - a) - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hpow]
      push_cast
      unfold power
      conv_lhs => rw [← Nat.add_sub_of_le h, pow_add]
      ring
    rw [hcast, Int.natAbs_natCast]
  have abs (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
    rw [← neg_sub, Int.natAbs_neg]
  have fact (a t : ℕ) (p : Primes k) :
      (2 ^ a * (2 ^ t - 1)).factorization p = (2 ^ t - 1).factorization p := by
    by_cases ht : (2 : ℕ) ^ t - 1 = 0
    · simp [ht]
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hne : (p : ℕ) ≠ 2 := by
      intro h
      have hd := (Nat.mem_primeFactors.mp p.property).2.1
      rw [h] at hd
      omega
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) ht, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd
        (fun h => hne ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))]
    simp
  funext p
  rcases le_total i j with h | h
  · simpa [intLabel, powerDepth, Nat.dist_eq_sub_of_le h, abs (power i) (power j), order i j h]
      using fact i (j - i) p
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    simpa [intLabel, powerDepth, order j i h] using fact j (i - j) p

theorem power_signature {k : ℕ} (E : Finset ℕ) (hk : k % 2 = 1) :
    integerSignature k (powers E) = signature (bktLabel (powerDepth k)) E := by
  classical
  ext f
  rw [mem_integerSignature, signature]
  constructor
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨s(i, j), mem_filter.mpr
      ⟨mk_mem_sym2_iff.mpr ⟨hi, hj⟩, fun h => hne (congrArg power (Sym2.mk_isDiag_iff.mp h))⟩, ?_⟩
    exact (power_diff_label hk).symm
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨hi, hj⟩ := mk_mem_sym2_iff.mp (mem_filter.mp he).1
      refine ⟨power i, mem_image_of_mem power hi, power j, mem_image_of_mem power hj, ?_, ?_⟩
      · exact fun h => (mem_filter.mp he).2 (Sym2.mk_isDiag_iff.mpr (power_strictMono.injective h))
      · exact power_diff_label hk

theorem power_tiles_iff_accepted {E : Finset ℕ} (hs : 1 < E.card) (hk : E.card % 2 = 1) :
    Tiles (powers E) ↔ accepted E.card (signature (bktLabel (powerDepth E.card)) E) := by
  have h := integer_tiles_iff_accepted (powers E) (by simpa using hs)
  rw [powers_card, power_signature E hk] at h
  exact h

theorem tiles_singleton (a : ℤ) : Tiles {a} := by
  refine ⟨Set.univ, fun x => ⟨a, by simp, ?_⟩⟩
  intro u hu
  simpa using hu.1

theorem tiles_pair (a b : ℤ) : Tiles ({a, b} : Finset ℤ) := by
  classical
  suffices ∀ x y : ℤ, x < y → Tiles ({x, y} : Finset ℤ) by
    rcases lt_trichotomy a b with h | rfl | h
    · exact this a b h
    · simpa using tiles_singleton a
    · simpa [Finset.pair_comm] using this b a h
  intro x y hxy
  let d := y - x
  have hd : 0 < d := by dsimp [d]; omega
  let T : Set ℤ := {t | t % (2 * d) < d}
  refine ⟨T, fun z => ?_⟩
  have hz : z - y = z - x - d := by dsimp [d]; ring
  have comp : ((z - y) % (2 * d) < d) ↔ ¬((z - x) % (2 * d) < d) := by
    rw [hz, Int.sub_emod, Int.emod_eq_of_lt (by omega : 0 ≤ d) (by omega : d < 2 * d)]
    have hlow := Int.emod_nonneg (z - x) (by omega : 2 * d ≠ 0)
    have hhigh := Int.emod_lt_of_pos (z - x) (by omega : 0 < 2 * d)
    by_cases h : (z - x) % (2 * d) < d
    · have he : ((z - x) % (2 * d) - d) % (2 * d) =
          (z - x) % (2 * d) + d := by
        have hm : (z - x) % (2 * d) - d ≡ (z - x) % (2 * d) + d [ZMOD 2 * d] := by
          apply Int.modEq_iff_dvd.mpr
          refine ⟨1, ?_⟩
          ring
        exact (show _ % (2 * d) = _ % (2 * d) from hm).trans
          (Int.emod_eq_of_lt (by omega) (by omega))
      rw [he]
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  by_cases h : z - x ∈ T
  · refine ⟨x, ⟨by simp, h⟩, ?_⟩
    rintro u ⟨hu, ht⟩
    rcases mem_insert.mp hu with rfl | hu
    · rfl
    · rw [mem_singleton.mp hu] at ht
      exact (comp.mp ht h).elim
  · refine ⟨y, ⟨by simp, comp.mpr h⟩, ?_⟩
    rintro u ⟨hu, ht⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact (h ht).elim
    · exact mem_singleton.mp hu

/-- The valuation label in order-and-lifting form. -/
theorem factorization_two_pow_sub_one (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (t : ℕ) (ht : 0 < t) :
    let d := orderOf (2 : ZMod p)
    ((2 : ℕ) ^ t - 1).factorization p =
      if d ∣ t then ((2 : ℕ) ^ d - 1).factorization p + (t / d).factorization p else 0 := by
  dsimp only
  let d := orderOf (2 : ZMod p)
  change _ = if d ∣ t then _ else _
  have hn2 : ¬p ∣ 2 := by
    intro hd
    rcases Nat.dvd_prime Nat.prime_two |>.mp hd with hh | hh
    · exact hp.ne_one hh
    · obtain ⟨r, hr⟩ := ho
      omega
  have hpow (s : ℕ) : 1 ≤ (2 : ℕ) ^ s := Nat.one_le_pow _ _ (by decide)
  have test (s : ℕ) : d ∣ s ↔ p ∣ (2 : ℕ) ^ s - 1 := by
    rw [show d = orderOf (2 : ZMod p) from rfl, orderOf_dvd_iff_pow_eq_one,
      ← sub_eq_zero, ← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub (hpow s),
      ZMod.natCast_eq_zero_iff]
  by_cases h : d ∣ t
  · rw [ite_eq_left h]
    have hm : d * (t / d) = t := Nat.mul_div_cancel' h
    have hd : 0 < d := by by_contra! hzero; simp [Nat.eq_zero_of_le_zero hzero, ht.ne'] at h
    have hq : 0 < t / d := by
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hm
      omega
    have nz (s : ℕ) (hs : 0 < s) : (2 : ℕ) ^ s - 1 ≠ 0 := by
      have ht' := Nat.pow_lt_pow_right (show 1 < 2 by decide) hs
      simp only [pow_zero] at ht'
      omega
    have hl := Nat.emultiplicity_pow_sub_pow hp ho ((test d).mp dvd_rfl)
      (fun h => hn2 (hp.dvd_of_dvd_pow h)) (t / d)
    rw [one_pow, ← pow_mul, hm] at hl
    rw [← padicValNat_eq_emultiplicity_of_ne_one hp.ne_one (nz t ht),
      ← padicValNat_eq_emultiplicity_of_ne_one hp.ne_one (nz d hd),
      ← padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hq.ne', ← Nat.cast_add] at hl
    simp only [Nat.factorization_def _ hp]
    exact_mod_cast hl
  · rw [ite_eq_right h, Nat.factorization_eq_zero_of_not_dvd (fun hd => h ((test t).mpr hd))]

end BKT
