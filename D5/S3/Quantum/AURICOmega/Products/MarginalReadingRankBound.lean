/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fair laws with no weight above the empty set: rank >= 1 + 2^(N-1) rankFactor N. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds

/-! A lower bound for the rank of a fair law.

For a fair law `c` on the sets of `N ≥ 1` cells in which no set carries more weight than the
empty set and whose flip value at the set of all cells is nonnegative, the rank
`∑ S with 0 < c S, 4 ^ |S|` is at least `1 + 2 ^ (N - 1) * rankFactor N`, where `rankFactor N`
is `4 N` for `N ≡ 2, 3 (mod 4)`, `5 N - 2` for `N ≡ 0 (mod 4)` and `5 N - 1` for
`N ≡ 1 (mod 4)`. Both hypotheses hold when all flip values are nonnegative, so every feature
map of a nonnegative marginal reading of `N ≥ 1` cells has at least this dimension. -/

noncomputable section

open scoped InnerProductSpace Quaternion

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds

variable {N : ℕ}

/-- The factor of the rank bound: `5 N - 2` if `N ≡ 0 (mod 4)`, `5 N - 1` if `N ≡ 1 (mod 4)`
and `4 N` otherwise. -/
def rankFactor (N : ℕ) : ℕ :=
  if N % 4 = 0 then 5 * N - 2 else if N % 4 = 1 then 5 * N - 1 else 4 * N

/-- The slope of the comparison polynomial: `5` if `N ≡ 0, 1 (mod 4)` and `4` otherwise. -/
private def slope (N : ℕ) : ℝ := if N % 4 = 0 ∨ N % 4 = 1 then 5 else 4

/-- The parity weight of the comparison polynomial: `2`, `1` or `0` according to `N mod 4`. -/
private def parityWeight (N : ℕ) : ℝ := if N % 4 = 0 then 2 else if N % 4 = 1 then 1 else 0

/-- The comparison polynomial `slope N * (2 k - N) + parityWeight N * (-1) ^ k`. -/
private def dualPoly (N k : ℕ) : ℝ := slope N * (2 * (k : ℝ) - N) + parityWeight N * (-1) ^ k

/-- `5 j + 2 ≤ 2 ^ (j + 1)` for every `j ≥ 4`. -/
private theorem five_mul_add_two_le (j : ℕ) (hj : 4 ≤ j) : 5 * j + 2 ≤ 2 ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h32 : 2 ^ 5 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

/-- The comparison polynomial is dominated by the exponential weight:
`2 ^ N * dualPoly N k ≤ 2 * 4 ^ k` for all `N` and `k`. -/
private theorem two_pow_mul_dualPoly_le (N k : ℕ) : 2 ^ N * dualPoly N k ≤ 2 * 4 ^ k := by
  have hs4 : 4 ≤ slope N := by unfold slope; split_ifs <;> norm_num
  have hs5 : slope N ≤ 5 := by unfold slope; split_ifs <;> norm_num
  have hp0 : 0 ≤ parityWeight N := by unfold parityWeight; split_ifs <;> norm_num
  have hp2 : parityWeight N ≤ 2 := by unfold parityWeight; split_ifs <;> norm_num
  have hpk : parityWeight N * (-1) ^ k ≤ parityWeight N := by
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> linarith
  unfold dualPoly
  rcases lt_or_ge (2 * k) N with h | h
  · have hk : 2 * (k : ℝ) - N ≤ -1 := by
      have : (2 * k + 1 : ℝ) ≤ N := by exact_mod_cast h
      linarith
    have hneg : slope N * (2 * (k : ℝ) - N) + parityWeight N * (-1) ^ k ≤ 0 := by
      nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by positivity)
  · obtain ⟨j, hj⟩ : ∃ j, 2 * k = N + j := ⟨2 * k - N, by omega⟩
    have hjr : 2 * (k : ℝ) - N = j := by
      have : (2 * k : ℝ) = N + j := by exact_mod_cast hj
      linarith
    have h4 : (2 : ℝ) * 4 ^ k = 2 ^ N * 2 ^ (j + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ', ← pow_add]
      congr 1
      omega
    rw [hjr, h4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_or_gt 4 j with hj4 | hj4
    · have h52 : (5 * j + 2 : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast five_mul_add_two_le j hj4
      have hsj : slope N * j ≤ 5 * j := mul_le_mul_of_nonneg_right hs5 (Nat.cast_nonneg j)
      linarith
    · have hN4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [Even.neg_one_pow ⟨r, hr⟩]
        interval_cases j <;> rcases hN4 with h | h | h | h <;>
          first | omega | (simp only [slope, parityWeight, h]; norm_num)
      · rw [Odd.neg_one_pow ⟨r, hr⟩]
        interval_cases j <;> rcases hN4 with h | h | h | h <;>
          first | omega | (simp only [slope, parityWeight, h]; norm_num)

/-- The factor of the bound in terms of the comparison polynomial. -/
private theorem rankFactor_cast (hN : 1 ≤ N) :
    (rankFactor N : ℝ) = slope N * N - parityWeight N := by
  have hN4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hN4 with h | h | h | h <;> simp only [rankFactor, slope, parityWeight, h] <;> norm_num
  all_goals
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-- A fair law of `N ≥ 1` cells in which no set carries more weight than the empty set and
whose flip value at the set of all cells is nonnegative has rank `∑ S with 0 < c S, 4 ^ |S|`
at least `1 + 2 ^ (N - 1) * rankFactor N`. -/
theorem rank_lower_bound (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) (hpar : 0 ≤ mixture c 1 (signFlip Finset.univ)) :
    1 + 2 ^ (N - 1) * rankFactor N ≤ ∑ S with 0 < c S, 4 ^ S.card := by
  have htot : ∑ S, c S = 1 := sum_eq_one hc ⟨0, hN⟩
  have hmean : ∑ S, c S * (S.card : ℝ) = N / 2 := sum_mul_card hc.sum_mem
  set p := c ∅ with hpdef
  have hp : 0 < p := by
    by_contra hp
    replace hp := not_lt.mp hp
    have := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => (hle S).trans hp
    simp only [Finset.sum_const_zero, htot] at this
    norm_num at this
  set E : ℝ := 2 ^ (N - 1) with hE
  have h2E : (2 : ℝ) ^ N = 2 * E := by
    rw [hE, ← pow_succ']
    congr 1
    omega
  -- the pointwise comparison
  have hpt : ∀ S : Finset (Fin N),
      c S / p * (E * dualPoly N S.card) +
          (if S = ∅ then 1 + E * (slope N * N - parityWeight N) else 0) ≤
        if 0 < c S then (4 : ℝ) ^ S.card else 0 := by
    intro S
    by_cases hS : S = ∅
    · rw [hS, ← hpdef]
      simp only [hp, ↓reduceIte, dualPoly, Finset.card_empty, Nat.cast_zero, pow_zero]
      rw [div_self hp.ne']
      apply le_of_eq
      ring
    · simp only [hS, ↓reduceIte, add_zero]
      rcases (hc.nonneg S).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp
      · simp only [hpos, ↓reduceIte]
        have ht0 : 0 ≤ c S / p := div_nonneg hpos.le hp.le
        have ht1 : c S / p ≤ 1 := (div_le_one hp).mpr (hle S)
        have hEQ : E * dualPoly N S.card ≤ 4 ^ S.card := by
          have := two_pow_mul_dualPoly_le N S.card
          rw [h2E] at this
          linarith
        rcases le_or_gt (E * dualPoly N S.card) 0 with hq | hq
        · exact (mul_nonpos_of_nonneg_of_nonpos ht0 hq).trans (by positivity)
        · exact (mul_le_of_le_one_left hq.le ht1).trans hEQ
  -- summing the comparison
  have hsum : ∑ S, c S / p * (E * dualPoly N S.card) =
      E / p * (slope N * (2 * ∑ S, c S * (S.card : ℝ) - N * ∑ S, c S) +
        parityWeight N * ∑ S, c S * (-1) ^ (S ∩ Finset.univ).card) := by
    simp only [Finset.mul_sum, Finset.inter_univ, dualPoly, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    field_simp
  have hnn : 0 ≤ ∑ S, c S / p * (E * dualPoly N S.card) := by
    rw [hsum, hmean, htot]
    have hX : 0 ≤ ∑ S, c S * (-1) ^ (S ∩ Finset.univ).card :=
      (mixture_one_flip c Finset.univ) ▸ hpar
    have hpw : 0 ≤ parityWeight N := by unfold parityWeight; split_ifs <;> norm_num
    have hz : slope N * (2 * ((N : ℝ) / 2) - N * 1) = 0 := by ring
    rw [hz, zero_add]
    exact mul_nonneg (by positivity) (mul_nonneg hpw hX)
  have hfin : (1 : ℝ) + E * (slope N * N - parityWeight N) ≤
      ∑ S with 0 < c S, (4 : ℝ) ^ S.card := by
    rw [Finset.sum_filter]
    refine le_trans ?_ (Finset.sum_le_sum fun S _ => hpt S)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ∅]
    simp only [Finset.mem_univ, ↓reduceIte]
    linarith
  rw [← rankFactor_cast hN, hE] at hfin
  exact_mod_cast hfin

/-- Every feature map of a nonnegative marginal reading of `N ≥ 1` unit-quaternion cells into a
real Euclidean space has dimension at least `1 + 2 ^ (N - 1) * rankFactor N`. -/
theorem rank_lower_bound_dim (hN : 1 ≤ N)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) : 1 + 2 ^ (N - 1) * rankFactor N ≤ r := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact (rank_lower_bound hN hc (le_empty fun A => h0 1 (signFlip A))
    (h0 1 (signFlip Finset.univ))).trans ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
