/- GID: D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence
   generality: G
   mirror-B: D5/B/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: A binary digit recurrence and signed gap for even reduced abelian complexity. -/

import Batteries.Tactic.OpenPrivate
import D5.S1.Words.Complexity.ThueMorseReducedAbelianEven

/-!
# Recurrence for the reduced abelian complexity of the Thue–Morse word

The two even lengths `4 * n` and `4 * n + 2`, for positive `n`, share a contribution
of `R (n + 1)`. The remaining terms come from the parities of the alternation extrema,
computed by reading the binary digits of `n`.
-/

namespace D5.S1.Words.Complexity

open private alternations runs reducedParikhOf
  from D5.S1.Words.Complexity.ThueMorseReducedAbelianOdd
open private min_le_alt alt_le_max extrema_bounds extrema_even extrema_odd
  weightedInterval complexity_weighted weightedInterval_shift even_complexity_intervals
  from D5.S1.Words.Complexity.ThueMorseReducedAbelianEven

/-- Parities of the minimum and maximum alternation counts at two consecutive edge counts. -/
structure AlternationParity where
  minBit : Nat
  maxBit : Nat
  nextMinBit : Nat
  nextMaxBit : Nat

private def AlternationParity.append (state : AlternationParity) : Bool → AlternationParity
  | false => ⟨state.maxBit, state.minBit, 1 - state.nextMaxBit, 1 - state.minBit⟩
  | true => ⟨1 - state.nextMaxBit, 1 - state.minBit, state.nextMaxBit, state.nextMinBit⟩

/-- Compute the four parities by reading the binary digits from most to least significant. -/
def alternationParity : Nat → AlternationParity :=
  Nat.binaryRec ⟨0, 0, 0, 1⟩ fun digit _ state => state.append digit

private theorem alternationParity_bit (digit : Bool) (n : Nat) :
    alternationParity (Nat.bit digit n) = (alternationParity n).append digit := by
  unfold alternationParity
  apply Nat.binaryRec_eq
  exact Or.inl rfl

private theorem alternationParity_spec (n : Nat) :
    alternationParity n =
      ⟨minAlternations n % 2, maxAlternations n % 2,
        minAlternations (n + 1) % 2, maxAlternations (n + 1) % 2⟩ := by
  induction n using Nat.binaryRec with
  | zero =>
      have boundsZero := extrema_bounds 0
      have boundsOne := extrema_bounds 1
      have minOne := min_le_alt 1 1
      have maxOne := alt_le_max 1 0
      rw [show alternations 1 1 = 0 by decide] at minOne
      rw [show alternations 1 0 = 1 by decide] at maxOne
      change (⟨0, 0, 0, 1⟩ : AlternationParity) = _
      simp only [Nat.zero_add]
      congr 1 <;> omega
  | bit digit n ih =>
      have bounds := extrema_bounds n
      have nextBounds := extrema_bounds (n + 1)
      have even := extrema_even n
      have odd := extrema_odd n
      rw [alternationParity_bit, ih]
      cases digit
      · rw [Nat.bit_false_apply, even.1, even.2, odd.1, odd.2]
        simp only [AlternationParity.append]
        congr 1 <;> omega
      · have nextEven := extrema_even (n + 1)
        rw [Nat.bit_true_apply, odd.1, odd.2, show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
          nextEven.1, nextEven.2]
        simp only [AlternationParity.append]
        congr 1 <;> omega

private theorem weightedInterval_add_even (a b n : Nat) :
    weightedInterval (2 * n + a) (2 * n + b) = weightedInterval a b := by
  unfold weightedInterval
  rw [← Finset.map_add_left_Icc a b (2 * n), Finset.sum_map]
  apply Finset.sum_congr rfl
  intro r _
  change 1 + (2 * n + r) % 2 = 1 + r % 2
  omega

private theorem even_recurrence_of_pos (n : Nat) (hn : 0 < n) :
    R (4 * n) = R (n + 1) + 1 + (alternationParity n).minBit ∧
    R (4 * n + 2) = R (n + 1) + 1 + (alternationParity n).maxBit := by
  obtain ⟨h4, h42⟩ := even_complexity_intervals n hn
  have bounds := (extrema_bounds n).1
  have interior :
      weightedInterval (2 * n + minAlternations n + 1)
        (2 * n + 1 + maxAlternations n) = R (n + 1) := by
    rw [complexity_weighted n]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      weightedInterval_add_even (minAlternations n + 1) (maxAlternations n + 1) n
  have addTop :
      R (4 * n + 2) = R (n + 1) + (1 + (2 * n + 1 + maxAlternations n + 1) % 2) := by
    rw [h42, ← interior]
    exact Finset.sum_Icc_succ_top (by omega) (fun r => 1 + r % 2)
  have shift := weightedInterval_shift (2 * n + minAlternations n)
    (2 * n + 1 + maxAlternations n) (by omega)
  rw [← h4, ← h42] at shift
  simp only [alternationParity_spec n]
  constructor <;> omega

private theorem reducedAbelianComplexity_zero : R 0 = 1 := by
  classical
  have emptyParikh (s : Nat) : reducedParikh 0 s = (0, 0) := by
    simp [reducedParikh, reducedParikhOf, runs]
  have classes : reducedAbelianClasses 0 = {(0, 0)} := by
    ext p
    simp only [reducedAbelianClasses, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨_, s, hs⟩
      exact hs.symm.trans (emptyParikh s)
    · rintro rfl
      exact ⟨⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩,
        0, emptyParikh 0⟩
  rw [R, classes, Finset.card_singleton]

/-- The two even recurrence branches and their signed difference, with the base case at zero. -/
theorem reducedAbelianComplexity_even_recurrence_and_signed_difference (n : Nat) :
    let state := alternationParity n
    (R (4 * n) = if n = 0 then 1 else R (n + 1) + 1 + state.minBit) ∧
    (R (4 * n + 2) = if n = 0 then 3 else R (n + 1) + 1 + state.maxBit) ∧
    ((R (4 * n + 2) : Int) - R (4 * n) = if n = 0 then 2
      else (state.maxBit : Int) - state.minBit) := by
  dsimp only
  by_cases hn : n = 0
  · subst n
    simp [reducedAbelianComplexity_zero, reducedAbelianComplexity_two]
  · obtain ⟨h4, h42⟩ := even_recurrence_of_pos n (Nat.pos_of_ne_zero hn)
    simp only [ite_eq_right hn]
    exact ⟨h4, h42, by omega⟩

#print axioms reducedAbelianComplexity_even_recurrence_and_signed_difference

end D5.S1.Words.Complexity
