/- GID: D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DeWittKeith/Progressions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The five progressions, divisor congruences, and exact parity claim. -/

import D5.S3.Combinatorics.Partitions.DeWittKeith.PartitionPairing
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Arithmetic for the five DeWitt–Keith progressions

The progression parameter ranges over all natural numbers.
-/

namespace D5.S3.Combinatorics.Partitions.DeWittKeith
open ArithmeticFunction

inductive Progression
  | mod16 | mod36 | mod72 | mod196 | mod252
  deriving DecidableEq

namespace Progression

def halfWeight : Progression → ℕ → ℕ
  | .mod16, n => 8 * n + 7
  | .mod36, n => 3 * (6 * n + 5)
  | .mod72, n => 3 * (12 * n + 7)
  | .mod196, n => 7 * (14 * n + 5)
  | .mod252, n => 3 * (42 * n + 19)

def weight : Progression → ℕ → ℕ
  | .mod16, n => 16 * n + 14
  | .mod36, n => 36 * n + 30
  | .mod72, n => 72 * n + 42
  | .mod196, n => 196 * n + 70
  | .mod252, n => 252 * n + 114

theorem weight_eq_twice_halfWeight (p : Progression) (n : ℕ) :
    p.weight n = 2 * p.halfWeight n := by
  cases p <;> simp only [weight, halfWeight] <;> omega

theorem halfWeight_odd (p : Progression) (n : ℕ) : p.halfWeight n % 2 = 1 := by
  cases p <;> simp only [halfWeight] <;> omega

private theorem noTwoSquares_of_mod_eight {N : ℕ} (hN : N % 8 = 6) :
    NoTwoSquares N := by
  intro s t h
  have check : ∀ a b : Fin 8, ((a.val * a.val) % 8 + (b.val * b.val) % 8) % 8 ≠ 6 := by
    decide
  apply check ⟨s % 8, Nat.mod_lt _ (by decide)⟩ ⟨t % 8, Nat.mod_lt _ (by decide)⟩
  change (((s % 8) * (s % 8)) % 8 + ((t % 8) * (t % 8)) % 8) % 8 = 6
  rw [← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod, ← pow_two, ← pow_two, h, hN]

private theorem noTwoSquares_of_prime_once {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hn : ¬ p ∣ q) : NoTwoSquares (2 * (p * q)) := by
  intro s t h
  have hp2 : ¬ p ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hq : q ≠ 0 := fun he => hn (he ▸ dvd_zero p)
  have hN : 2 * (p * q) ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero hp.ne_zero hq)
  have hm : p ∈ (2 * (p * q)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right (dvd_mul_right p q) 2, hN⟩
  have : Fact p.Prime := ⟨hp⟩
  have he := Nat.eq_sq_add_sq_iff.mp ⟨s, t, h.symm⟩ p hm hp4
  rw [padicValNat.mul (by decide) (mul_ne_zero hp.ne_zero hq), padicValNat.mul hp.ne_zero hq,
    padicValNat.eq_zero_of_not_dvd hp2, padicValNat.self hp.one_lt,
    padicValNat.eq_zero_of_not_dvd hn] at he
  exact (by decide : ¬ Even (0 + (1 + 0) : ℕ)) he

private theorem nonsquare_of_residue {q d r : ℕ} (hd : 0 < d) (hq : q % d = r)
    (hr : ∀ a : Fin d, a.val * a.val % d ≠ r) :
    ∀ t : ℕ, t ^ 2 ≠ q := by
  intro t ht
  apply hr ⟨t % d, Nat.mod_lt _ hd⟩
  change (t % d) * (t % d) % d = r
  rw [← Nat.mul_mod, ← pow_two, ht, hq]

private theorem halfWeight_factorization (p : Progression) (hp : p ≠ .mod16) (n : ℕ) :
    ∃ r q : ℕ, p.halfWeight n = r * q ∧
      r.Prime ∧ r % 4 = 3 ∧ ¬ r ∣ q ∧ ∀ t : ℕ, t ^ 2 ≠ q := by
  cases p with
  | mod16 => exact (hp rfl).elim
  | mod36 =>
    refine ⟨3, 6 * n + 5, rfl, by decide, rfl, by omega, ?_⟩
    exact nonsquare_of_residue (d := 3) (r := 2) (by decide) (by omega) (by decide)
  | mod72 =>
    refine ⟨3, 12 * n + 7, rfl, by decide, rfl, by omega, ?_⟩
    exact nonsquare_of_residue (d := 4) (r := 3) (by decide) (by omega) (by decide)
  | mod196 =>
    refine ⟨7, 14 * n + 5, rfl, by decide, rfl, by omega, ?_⟩
    exact nonsquare_of_residue (d := 7) (r := 5) (by decide) (by omega) (by decide)
  | mod252 =>
    refine ⟨3, 42 * n + 19, rfl, by decide, rfl, by omega, ?_⟩
    exact nonsquare_of_residue (d := 7) (r := 5) (by decide) (by omega) (by decide)

theorem noTwoSquares (p : Progression) (n : ℕ) : NoTwoSquares (p.weight n) := by
  by_cases hp : p = .mod16
  · subst p
    apply noTwoSquares_of_mod_eight
    simp only [weight]
    omega
  · obtain ⟨r, q, he, hr, hr4, hq, _⟩ := p.halfWeight_factorization hp n
    rw [p.weight_eq_twice_halfWeight, he]
    exact noTwoSquares_of_prime_once hr hr4 hq

private theorem divisor_congruences_of_prime_mul {p q : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (hn : ¬ p ∣ q) (hq : ∀ t : ℕ, t ^ 2 ≠ q) :
    (p * q).divisors.card % 4 = 0 ∧ sigma 1 (p * q) % 4 = 0 := by
  have hcop := hp.coprime_iff_not_dvd.mpr hn
  have hz := (isMultiplicative_sigma (k := 0)).map_mul_of_coprime hcop
  have ho := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have h0p : sigma 0 p = 2 := by simpa using sigma_zero_apply_prime_pow (i := 1) hp
  have h1p : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  rw [h0p, sigma_zero_apply, sigma_zero_apply] at hz
  rw [h1p] at ho
  constructor
  · have hcard := two_mul_card_factorPair q hq
    omega
  · rw [ho]
    have hp' : (p + 1) % 4 = 0 := by omega
    rw [Nat.mul_mod, hp', zero_mul, Nat.zero_mod]

theorem divisor_congruences (p : Progression) (hp : p ≠ .mod16) (n : ℕ) :
    (p.halfWeight n).divisors.card % 4 = 0 ∧ sigma 1 (p.halfWeight n) % 4 = 0 := by
  obtain ⟨r, q, he, hr, hr4, hn, hq⟩ := p.halfWeight_factorization hp n
  rw [he]
  exact divisor_congruences_of_prime_mul hr hr4 hn hq

theorem swapContribution_mod_four (p : Progression) (n : ℕ) :
    (2 * Fintype.card (SwapDomain (p.weight n))) % 4 = 0 := by
  rw [p.weight_eq_twice_halfWeight]
  have hsq := p.noTwoSquares n
  rw [p.weight_eq_twice_halfWeight] at hsq
  rw [SwapDomain.twice_card_mod_four (p.halfWeight_odd n) hsq]
  by_cases hp : p = .mod16
  · subst p
    have hm : (halfWeight .mod16 n) % 4 ≠ 1 := by
      simp only [halfWeight]
      omega
    rw [ite_eq_right hm, Nat.zero_mod]
  · split
    · exact (p.divisor_congruences hp n).1
    · rfl

end Progression

noncomputable def rankCount (N : ℕ) (rank : Partition → ℤ) (residue : Fin 2) : ℕ :=
  Fintype.card {x : AtWeight N // rank x.val % 2 = (residue.val : ℤ)}

private theorem rankCount_add (N : ℕ) (rank : Partition → ℤ) :
    rankCount N rank 0 + rankCount N rank 1 = Fintype.card (AtWeight N) := by
  classical
  have hcompl (x : AtWeight N) : (¬rank x.val % 2 = 0) ↔ rank x.val % 2 = 1 := by
    omega
  calc
    rankCount N rank 0 + rankCount N rank 1 =
        Fintype.card {x : AtWeight N // rank x.val % 2 = 0} +
          Fintype.card {x : AtWeight N // ¬ rank x.val % 2 = 0} := by
      exact congrArg (rankCount N rank 0 + ·)
        (Fintype.card_congr (Equiv.subtypeEquivRight fun x => (hcompl x).symm))
    _ = Fintype.card (AtWeight N) := by
      have hc := Fintype.card_subtype_compl (fun x : AtWeight N => rank x.val % 2 = 0)
      have hle := Fintype.card_subtype_le (fun x : AtWeight N => rank x.val % 2 = 0)
      omega

/-- The parity claims of the numbered conjecture, with the Dyson exception. -/
def ConjectureOne : Prop :=
  ∀ (p : Progression) (n : ℕ) (residue : Fin 2),
    rankCount (p.weight n) Partition.rankTwo residue % 4 = 0 ∧
    (p ≠ .mod16 → rankCount (p.weight n) Partition.dyson residue % 4 = 0)

private theorem rankCount_mod_four_of_even_and_total {N : ℕ} {rank : Partition → ℤ}
    (he : rankCount N rank 0 % 4 = 0) (ht : Fintype.card (AtWeight N) % 4 = 0)
    (r : Fin 2) : rankCount N rank r % 4 = 0 := by
  have hr : r = 0 ∨ r = 1 := by
    have hlt := r.isLt
    have hv : r.val = 0 ∨ r.val = 1 := by omega
    rcases hv with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hr with rfl | rfl
  · exact he
  · have hsum := rankCount_add N rank
    omega

/-- Reduces the conjecture to the two class-counting identities and the unrefined total. -/
theorem conjectureOne_of_counts
    (hPair : ∀ (p : Progression) (n : ℕ),
      rankCount (p.weight n) Partition.rankTwo 0 % 4 =
        (2 * Fintype.card (SwapDomain (p.weight n))) % 4)
    (hDyson : ∀ (p : Progression) (n : ℕ), p ≠ .mod16 →
      (rankCount (p.weight n) Partition.dyson 0 : ℤ) =
        rankCount (p.weight n) Partition.rankTwo 0 +
          sigma 1 (p.halfWeight n) - (p.halfWeight n).divisors.card)
    (hTotal : ∀ (p : Progression) (n : ℕ), Fintype.card (AtWeight (p.weight n)) % 4 = 0) :
    ConjectureOne := by
  intro p n r
  have hEven := (hPair p n).trans (p.swapContribution_mod_four n)
  refine ⟨rankCount_mod_four_of_even_and_total hEven (hTotal p n) r, fun hp => ?_⟩
  have he := hDyson p n hp
  obtain ⟨hd, hs⟩ := p.divisor_congruences hp n
  exact rankCount_mod_four_of_even_and_total (by omega) (hTotal p n) r

end D5.S3.Combinatorics.Partitions.DeWittKeith
