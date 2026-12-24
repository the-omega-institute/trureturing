/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fair laws: rank >= 1 + 2^(N-1) rankFactor N, and equality forces a linear code. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank

/-! A lower bound for the rank of a fair law, and the laws that attain it.

For a fair law `c` on the sets of `N ≥ 1` cells in which no set carries more weight than the
empty set and whose flip value at the set of all cells is nonnegative, the rank
`∑ S with 0 < c S, 4 ^ |S|` is at least `1 + 2 ^ (N - 1) * rankFactor N`, where `rankFactor N`
is `4 N` for `N ≡ 2, 3 (mod 4)`, `5 N - 2` for `N ≡ 0 (mod 4)` and `5 N - 1` for
`N ≡ 1 (mod 4)`. Both hypotheses hold when all flip values are nonnegative, so every feature
map of a nonnegative marginal reading of `N ≥ 1` cells has at least this dimension.

Behind the bound is an exact identity for every fair law: `c ∅` times the rank is `c ∅` times the
bound plus a multiple of the flip value at the set of all cells plus the terms
`4 ^ |S| * c ∅ - 2 ^ (N - 1) * dualPoly N |S| * c S` of the nonempty sets of positive weight,
where `dualPoly N k` is an explicit integer with `2 ^ (N - 1) * dualPoly N k ≤ 4 ^ k`.

If all flip values are nonnegative and the rank equals the bound, the law is the code law of a
linear binary code with `2 ^ k` members whose nonempty members have the sizes at which the
comparison behind the bound is tight, its flip value at the set of all cells vanishes when
`N ≡ 0, 1 (mod 4)`, and `N = 2 ^ k`, `N + 3 = 2 ^ (k + 1)`, `N + 2 = 2 ^ (k + 1)` or
`N + 1 = 2 ^ k` according as `N ≡ 0, 1, 2, 3 (mod 4)`. -/

noncomputable section

open scoped InnerProductSpace Quaternion symmDiff Finset

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws

variable {N : ℕ}

/-- The factor of the rank bound: `5 N - 2` if `N ≡ 0 (mod 4)`, `5 N - 1` if `N ≡ 1 (mod 4)`
and `4 N` otherwise. -/
def rankFactor (N : ℕ) : ℕ :=
  if N % 4 = 0 then 5 * N - 2 else if N % 4 = 1 then 5 * N - 1 else 4 * N

/-- The slope of the comparison polynomial: `5` if `N ≡ 0, 1 (mod 4)` and `4` otherwise. -/
def slope (N : ℕ) : ℤ := if N % 4 = 0 ∨ N % 4 = 1 then 5 else 4

/-- The parity weight of the comparison polynomial: `2`, `1` or `0` according to `N mod 4`. -/
def parityWeight (N : ℕ) : ℤ := if N % 4 = 0 then 2 else if N % 4 = 1 then 1 else 0

/-- The comparison polynomial `slope N * (2 k - N) + parityWeight N * (-1) ^ k`. -/
def dualPoly (N k : ℕ) : ℤ := slope N * (2 * (k : ℤ) - N) + parityWeight N * (-1) ^ k

/-- The constant part of the excess `2 k - N` at a size `k` where the comparison is tight:
`1` if `N ≡ 0, 3 (mod 4)` and `2` otherwise. -/
private def excessConst (N : ℕ) : ℝ := if N % 4 = 0 ∨ N % 4 = 3 then 1 else 2

/-- The parity part of the excess `2 k - N` at a size `k` where the comparison is tight:
`-1`, `1` or `0` according to `N mod 4`. -/
private def excessSign (N : ℕ) : ℝ := if N % 4 = 0 then -1 else if N % 4 = 1 then 1 else 0

/-- The four coefficients of the comparison, by the residue of `N` modulo four. -/
private theorem coeffs (N : ℕ) :
    (N % 4 = 0 → slope N = 5 ∧ parityWeight N = 2 ∧ excessConst N = 1 ∧ excessSign N = -1) ∧
    (N % 4 = 1 → slope N = 5 ∧ parityWeight N = 1 ∧ excessConst N = 2 ∧ excessSign N = 1) ∧
    (N % 4 = 2 → slope N = 4 ∧ parityWeight N = 0 ∧ excessConst N = 2 ∧ excessSign N = 0) ∧
    (N % 4 = 3 → slope N = 4 ∧ parityWeight N = 0 ∧ excessConst N = 1 ∧ excessSign N = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [slope, parityWeight, excessConst, excessSign, h]

/-- `5 j + 2 < 2 ^ (j + 1)` for every `j ≥ 4`. -/
private theorem five_mul_add_two_lt (j : ℕ) (hj : 4 ≤ j) : 5 * j + 2 < 2 ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h32 : 2 ^ 5 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

/-- The comparison polynomial is dominated by the exponential weight:
`2 ^ N * dualPoly N k ≤ 2 * 4 ^ k` for all `N` and `k`; where the two agree, the excess `2 k - N`
is `excessConst N + excessSign N * (-1) ^ k`. -/
private theorem two_pow_mul_dualPoly_le (N k : ℕ) :
    (2 : ℝ) ^ N * dualPoly N k ≤ 2 * 4 ^ k ∧
      ((2 : ℝ) ^ N * dualPoly N k = 2 * 4 ^ k →
        2 * (k : ℝ) - N = excessConst N + excessSign N * (-1) ^ k) := by
  have hs4 : (4 : ℝ) ≤ slope N := by unfold slope; split_ifs <;> norm_num
  have hs5 : (slope N : ℝ) ≤ 5 := by unfold slope; split_ifs <;> norm_num
  have hp0 : (0 : ℝ) ≤ parityWeight N := by unfold parityWeight; split_ifs <;> norm_num
  have hp2 : (parityWeight N : ℝ) ≤ 2 := by unfold parityWeight; split_ifs <;> norm_num
  have hpk : (parityWeight N : ℝ) * (-1) ^ k ≤ parityWeight N := by
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> linarith
  have h4pos : (0 : ℝ) < 2 * 4 ^ k := by positivity
  unfold dualPoly
  push_cast
  rcases lt_or_ge (2 * k) N with h | h
  · have hk : 2 * (k : ℝ) - N ≤ -1 := by
      have : (2 * k + 1 : ℝ) ≤ N := by exact_mod_cast h
      linarith
    have hneg : (slope N : ℝ) * (2 * (k : ℝ) - N) + parityWeight N * (-1) ^ k ≤ 0 := by
      nlinarith
    have hle := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 ^ N) hneg
    exact ⟨hle.trans h4pos.le, fun he => absurd he (by linarith)⟩
  · obtain ⟨j, hj⟩ : ∃ j, 2 * k = N + j := ⟨2 * k - N, by omega⟩
    have hjr : 2 * (k : ℝ) - N = j := by
      have : (2 * k : ℝ) = N + j := by exact_mod_cast hj
      linarith
    have h4 : (2 : ℝ) * 4 ^ k = 2 ^ N * 2 ^ (j + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ', ← pow_add]
      congr 1
      omega
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    rw [hjr, h4]
    rcases le_or_gt 4 j with hj4 | hj4
    · have h52 : (5 * j + 2 : ℝ) < 2 ^ (j + 1) := by exact_mod_cast five_mul_add_two_lt j hj4
      have hsj : (slope N : ℝ) * j ≤ 5 * j := mul_le_mul_of_nonneg_right hs5 (Nat.cast_nonneg j)
      have hlt : (slope N : ℝ) * j + parityWeight N * (-1) ^ k < 2 ^ (j + 1) := by linarith
      refine ⟨(mul_lt_mul_of_pos_left hlt h2N).le, fun he => ?_⟩
      exact absurd (mul_left_cancel₀ h2N.ne' he) hlt.ne
    · rw [mul_le_mul_iff_of_pos_left h2N]
      have hN4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
      refine ⟨?_, fun he => ?_⟩
      · rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [Even.neg_one_pow ⟨r, hr⟩]
          interval_cases j <;> rcases hN4 with h | h | h | h <;>
            first | omega | (simp only [slope, parityWeight, h]; norm_num)
        · rw [Odd.neg_one_pow ⟨r, hr⟩]
          interval_cases j <;> rcases hN4 with h | h | h | h <;>
            first | omega | (simp only [slope, parityWeight, h]; norm_num)
      · replace he := mul_left_cancel₀ h2N.ne' he
        have hc := coeffs N
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [Even.neg_one_pow ⟨r, hr⟩] at he ⊢
          rcases hN4 with h | h | h | h <;>
            [have hv := hc.1 h; have hv := hc.2.1 h; have hv := hc.2.2.1 h;
              have hv := hc.2.2.2 h] <;>
            simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] at he ⊢ <;>
            interval_cases j <;> first | omega | (revert he; norm_num)
        · rw [Odd.neg_one_pow ⟨r, hr⟩] at he ⊢
          rcases hN4 with h | h | h | h <;>
            [have hv := hc.1 h; have hv := hc.2.1 h; have hv := hc.2.2.1 h;
              have hv := hc.2.2.2 h] <;>
            simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] at he ⊢ <;>
            interval_cases j <;> first | omega | (revert he; norm_num)

/-- At the empty set the comparison polynomial is minus the factor of the rank bound. -/
theorem dualPoly_zero (hN : 1 ≤ N) : dualPoly N 0 = -(rankFactor N : ℤ) := by
  unfold dualPoly rankFactor slope parityWeight
  split_ifs <;> omega

/-- The exact excess of the rank. For a fair law `c` on `N ≥ 1` cells, `c ∅` times the rank
`∑ S with 0 < c S, 4 ^ |S|` is `c ∅ * (1 + 2 ^ (N - 1) * rankFactor N)` plus
`2 ^ (N - 1) * parityWeight N` times the flip value at the set of all cells plus the sum of
`4 ^ |S| * c ∅ - 2 ^ (N - 1) * dualPoly N |S| * c S` over the nonempty sets of positive weight. -/
theorem empty_mul_rank_eq (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c) :
    c ∅ * ((∑ S with 0 < c S, 4 ^ #S : ℕ) : ℝ) =
      c ∅ * ((1 + 2 ^ (N - 1) * rankFactor N : ℕ) : ℝ) +
        2 ^ (N - 1) * parityWeight N * mixture c 1 (signFlip Finset.univ) +
        ∑ S with 0 < c S ∧ S ≠ ∅, (4 ^ #S * c ∅ - 2 ^ (N - 1) * dualPoly N #S * c S) := by
  have hpt : ∀ S, c ∅ * (if 0 < c S then (4 : ℝ) ^ #S else 0) =
      ((if S = ∅ then c ∅ * (1 + 2 ^ (N - 1) * (rankFactor N : ℝ)) else 0) +
        2 ^ (N - 1) * dualPoly N #S * c S) +
        if 0 < c S ∧ S ≠ ∅ then 4 ^ #S * c ∅ - 2 ^ (N - 1) * dualPoly N #S * c S else 0 := by
    intro S
    have h0 : (dualPoly N 0 : ℝ) = -(rankFactor N : ℝ) := by exact_mod_cast dualPoly_zero hN
    rcases (hc.nonneg S).eq_or_lt with h | h
    · by_cases hS : S = ∅
      · subst hS
        simp [← h]
      · simp [← h, hS]
    · by_cases hS : S = ∅
      · subst hS
        simp only [h, Finset.card_empty, h0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
        ring
      · simp only [h, hS, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
        ring
  have hw : ∑ S, 2 ^ (N - 1) * (dualPoly N #S : ℝ) * c S =
      2 ^ (N - 1) * parityWeight N * mixture c 1 (signFlip Finset.univ) := by
    have hexp : ∀ S : Finset (Fin N), 2 ^ (N - 1) * (dualPoly N #S : ℝ) * c S =
        2 ^ (N - 1) * slope N * (2 * (c S * (#S : ℝ)) - N * c S) +
          2 ^ (N - 1) * parityWeight N * (c S * (-1) ^ #S) := by
      intro S
      rw [dualPoly]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun S _ => hexp S, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_mul_card hc.sum_mem, sum_eq_one hc ⟨0, hN⟩, mixture_one_flip]
    simp only [Finset.inter_univ]
    ring
  push_cast
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.sum_congr rfl fun S _ => hpt S,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hw, Finset.sum_ite_eq' Finset.univ ∅]
  simp

/-- The slack of the rank bound. For a fair law `c` on `N ≥ 1` cells in which no set carries
more weight than the empty set, the empty set has positive weight, and the rank exceeds
`1 + 2 ^ (N - 1) * rankFactor N` by a sum of nonnegative gaps, one for each set, plus
`2 ^ (N - 1) / c ∅ * parityWeight N` times the flip value at the set of all cells. A nonempty set
of positive weight and zero gap has the weight of the empty set and a size where the comparison
is tight. -/
private theorem rank_slack (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) :
    0 < c ∅ ∧ ∃ g : Finset (Fin N) → ℝ, (∀ S, 0 ≤ g S) ∧
      (∀ S, S ≠ ∅ → 0 < c S → g S = 0 →
        c S = c ∅ ∧ (2 : ℝ) ^ N * dualPoly N S.card = 2 * 4 ^ S.card) ∧
      ∑ S with 0 < c S, (4 : ℝ) ^ S.card = 1 + 2 ^ (N - 1) * (rankFactor N : ℝ) + ∑ S, g S +
        2 ^ (N - 1) / c ∅ * (parityWeight N * mixture c 1 (signFlip Finset.univ)) := by
  have hp : 0 < c ∅ := by
    by_contra hp
    have := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => (hle S).trans (not_lt.mp hp)
    simp only [Finset.sum_const_zero, sum_eq_one hc ⟨0, hN⟩] at this
    norm_num at this
  have hid := empty_mul_rank_eq hN hc
  set p := c ∅ with hpdef
  set E : ℝ := 2 ^ (N - 1) with hE
  have h2E : (2 : ℝ) ^ N = 2 * E := by
    rw [hE, ← pow_succ']
    congr 1
    omega
  have hEQ : ∀ k, E * dualPoly N k ≤ 4 ^ k := by
    intro k
    have := (two_pow_mul_dualPoly_le N k).1
    rw [h2E] at this
    linarith
  refine ⟨hp, fun S => if 0 < c S ∧ S ≠ ∅ then 4 ^ #S - c S / p * (E * dualPoly N #S) else 0,
    fun S => ?_, fun S hS0 hS hg => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · have ht0 : 0 ≤ c S / p := div_nonneg h.1.le hp.le
      have ht1 : c S / p ≤ 1 := (div_le_one hp).mpr (hle S)
      rw [sub_nonneg]
      rcases le_or_gt (E * dualPoly N #S) 0 with hq | hq
      · exact (mul_nonpos_of_nonneg_of_nonpos ht0 hq).trans (by positivity)
      · exact (mul_le_of_le_one_left hq.le ht1).trans (hEQ _)
    · exact le_rfl
  · simp only [hS, hS0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, sub_eq_zero] at hg
    have ht1 : c S / p ≤ 1 := (div_le_one hp).mpr (hle S)
    have ht0 : 0 < c S / p := div_pos hS hp
    have hQ := hEQ S.card
    have h4 : (0 : ℝ) < 4 ^ S.card := by positivity
    have hQpos : 0 < E * dualPoly N S.card := by
      by_contra hq
      nlinarith
    have hQeq : E * dualPoly N S.card = 4 ^ S.card := by nlinarith
    have hteq : c S / p = 1 := by nlinarith
    refine ⟨(div_eq_one_iff_eq hp.ne').mp hteq, ?_⟩
    rw [h2E, mul_assoc, hQeq]
  · have hsum : ∑ S with 0 < c S ∧ S ≠ ∅, (4 ^ #S * p - E * dualPoly N #S * c S) =
        p * ∑ S with 0 < c S ∧ S ≠ ∅, (4 ^ #S - c S / p * (E * dualPoly N #S)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      field_simp
    rw [hsum] at hid
    push_cast at hid
    rw [← Finset.sum_filter]
    refine mul_left_cancel₀ hp.ne' (hid.trans ?_)
    field_simp
    ring

/-- A fair law of `N ≥ 1` cells in which no set carries more weight than the empty set and
whose flip value at the set of all cells is nonnegative has rank `∑ S with 0 < c S, 4 ^ |S|`
at least `1 + 2 ^ (N - 1) * rankFactor N`. -/
theorem rank_lower_bound (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) (hpar : 0 ≤ mixture c 1 (signFlip Finset.univ)) :
    1 + 2 ^ (N - 1) * rankFactor N ≤ ∑ S with 0 < c S, 4 ^ S.card := by
  obtain ⟨hp, g, hg, -, hrank⟩ := rank_slack hN hc hle
  have hpw : (0 : ℝ) ≤ parityWeight N := by unfold parityWeight; split_ifs <;> norm_num
  have hgs := Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) => hg S
  have hlast : 0 ≤ 2 ^ (N - 1) / c ∅ * (parityWeight N * mixture c 1 (signFlip Finset.univ)) :=
    mul_nonneg (div_nonneg (by positivity) hp.le) (mul_nonneg hpw hpar)
  have hfin : (1 : ℝ) + 2 ^ (N - 1) * (rankFactor N : ℝ) ≤
      ∑ S with 0 < c S, (4 : ℝ) ^ S.card := by
    rw [hrank]
    linarith
  exact_mod_cast hfin

/-- Equality in the rank bound. Let `c` be a fair law on `N ≥ 1` cells with nonnegative flip
values and rank `∑ S with 0 < c S, 4 ^ |S|` equal to `1 + 2 ^ (N - 1) * rankFactor N`. Then `c`
is the code law of a family `K` that contains the empty set, is closed under symmetric
difference and has `2 ^ k` members; the flip value of `c` at the set of all cells is zero if
`N ≡ 0, 1 (mod 4)`; `N = 2 ^ k` if `N ≡ 0`, `N + 3 = 2 ^ (k + 1)` if `N ≡ 1`,
`N + 2 = 2 ^ (k + 1)` if `N ≡ 2` and `N + 1 = 2 ^ k` if `N ≡ 3 (mod 4)`; and every nonempty
member `S` of `K` has `2 |S| = N + 1 - (-1) ^ |S|`, `N + 2 + (-1) ^ |S|`, `N + 2` or `N + 1`
in these four cases. -/
theorem eq_rank_bound (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    (heq : ∑ S with 0 < c S, 4 ^ S.card = 1 + 2 ^ (N - 1) * rankFactor N) :
    ∃ K : Finset (Finset (Fin N)), ∃ k, ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      c = codeLaw K ∧ K.card = 2 ^ k ∧
      (N % 4 = 0 ∨ N % 4 = 1 → mixture c 1 (signFlip Finset.univ) = 0) ∧
      ((N % 4 = 0 → N = 2 ^ k) ∧ (N % 4 = 1 → N + 3 = 2 ^ (k + 1)) ∧
        (N % 4 = 2 → N + 2 = 2 ^ (k + 1)) ∧ (N % 4 = 3 → N + 1 = 2 ^ k)) ∧
      ∀ S ∈ K, S ≠ ∅ →
        (N % 4 = 0 → 2 * (S.card : ℤ) = N + 1 - (-1) ^ S.card) ∧
        (N % 4 = 1 → 2 * (S.card : ℤ) = N + 2 + (-1) ^ S.card) ∧
        (N % 4 = 2 → 2 * S.card = N + 2) ∧ (N % 4 = 3 → 2 * S.card = N + 1) := by
  obtain ⟨hp, g, hg, htight, hrank⟩ := rank_slack hN hc (le_empty hf)
  have htot : ∑ S, c S = 1 := sum_eq_one hc ⟨0, hN⟩
  have hmean : ∑ S, c S * (S.card : ℝ) = N / 2 := sum_mul_card hc.sum_mem
  set p := c ∅ with hpdef
  set X := mixture c 1 (signFlip Finset.univ) with hX
  have hX' : X = ∑ S, c S * (-1) ^ S.card := by
    rw [hX, mixture_one_flip]
    simp only [Finset.inter_univ]
  have hpw : (0 : ℝ) ≤ parityWeight N := by unfold parityWeight; split_ifs <;> norm_num
  have hrank' : (∑ S with 0 < c S, (4 : ℝ) ^ S.card) = 1 + 2 ^ (N - 1) * (rankFactor N : ℝ) := by
    exact_mod_cast heq
  have hEp : 0 < (2 : ℝ) ^ (N - 1) / p := div_pos (by positivity) hp
  have hlast : 0 ≤ 2 ^ (N - 1) / p * (parityWeight N * X) :=
    mul_nonneg hEp.le (mul_nonneg hpw (hf _))
  have hgs := Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) => hg S
  have hgs0 : ∑ S, g S = 0 := by linarith
  have hpX : parityWeight N * X = 0 := by
    have h1 : 2 ^ (N - 1) / p * (parityWeight N * X) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hEp.ne'
  have hg0 : ∀ S, g S = 0 := fun S =>
    (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hg S).mp hgs0 S (Finset.mem_univ S)
  -- each set of positive weight is flat, and each nonempty one has a tight size
  have hflat : ∀ S, 0 < c S → c S = p ∧
      (S ≠ ∅ → 2 * (S.card : ℝ) - N = excessConst N + excessSign N * (-1) ^ S.card) := by
    intro S hS
    by_cases hS0 : S = ∅
    · exact ⟨by rw [hS0], fun h => absurd hS0 h⟩
    obtain ⟨h1, h2⟩ := htight S hS0 hS (hg0 S)
    exact ⟨h1, fun _ => (two_pow_mul_dualPoly_le N S.card).2 h2⟩
  -- the weighted excess
  have hexc : ∀ S, c S * (2 * (S.card : ℝ) - N) =
      c S * (excessConst N + excessSign N * (-1) ^ S.card) -
        if S = ∅ then p * (N + excessConst N + excessSign N) else 0 := by
    intro S
    by_cases hS0 : S = ∅
    · subst hS0
      simp only [Finset.card_empty, Nat.cast_zero, pow_zero, ↓reduceIte, ← hpdef]
      ring
    · simp only [hS0, ↓reduceIte, sub_zero]
      rcases (hc.nonneg S).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [(hflat S hpos).2 hS0]
  have hN4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  have hsX : excessSign N * X = 0 := by
    rcases hN4 with h | h | h | h <;>
      simp only [excessSign, parityWeight, h] at hpX ⊢ <;> norm_num at hpX ⊢ <;> linarith
  have hkey : excessConst N = p * (N + excessConst N + excessSign N) := by
    have hL : ∑ S, c S * (2 * (S.card : ℝ) - N) = 0 := by
      have h2 : ∑ S, c S * (2 * (S.card : ℝ)) = 2 * ∑ S, c S * S.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, htot, h2, hmean]
      ring
    have hR : ∑ S, (c S * (excessConst N + excessSign N * (-1) ^ S.card) -
        if S = ∅ then p * (N + excessConst N + excessSign N) else 0) =
        excessConst N + excessSign N * X - p * (N + excessConst N + excessSign N) := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ ∅]
      simp only [Finset.mem_univ, ↓reduceIte]
      have h3 : ∑ S, c S * (excessConst N + excessSign N * (-1) ^ S.card) =
          excessConst N * ∑ S, c S + excessSign N * ∑ S, c S * (-1) ^ S.card := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => by ring
      rw [h3, htot, ← hX']
      ring
    have h := Finset.sum_congr rfl fun S (_ : S ∈ Finset.univ) => hexc S
    rw [hL, hR, hsX] at h
    linarith
  -- the law is a code law, and the code has a power of two members
  obtain ⟨K, hK0, hKcl, hcK⟩ :=
    (eq_empty_of_pos_iff_exists_codeLaw hc.nonneg htot hf).mp fun S hS => (hflat S hS).1
  have hKpos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, hK0⟩)
  have hpK : p * K.card = 1 := by
    have hpv : p = 1 / K.card := by
      rw [hpdef, hcK]
      simp only [codeLaw, hK0, ↓reduceIte]
    rw [hpv, div_mul_cancel₀ _ hKpos.ne']
  have hflip01 : ∀ A, mixture c 1 (signFlip A) = 0 ∨ mixture c 1 (signFlip A) = 1 := by
    intro A
    rw [hcK, mixture_one_flip_codeLaw hK0 hKcl]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcount : ((#{A | mixture c 1 (signFlip A) = 1} : ℕ) : ℝ) = 2 ^ N * p := by
    have h := sum_mixture_one_flip c ∅
    simp only [Finset.empty_inter, Finset.card_empty, pow_zero, one_mul] at h
    rw [hpdef, ← h, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    rcases hflip01 A with h0 | h1
    · rw [h0]
      simp
    · rw [h1]
      simp
  have hdvd : K.card ∣ 2 ^ N := by
    refine ⟨#{A | mixture c 1 (signFlip A) = 1}, ?_⟩
    have : ((2 ^ N : ℕ) : ℝ) = (K.card * #{A | mixture c 1 (signFlip A) = 1} : ℕ) := by
      push_cast
      rw [hcount, ← mul_assoc, mul_comm (K.card : ℝ), mul_assoc, mul_comm (K.card : ℝ) _, hpK]
      ring
    exact_mod_cast this
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hMk : (K.card : ℝ) * excessConst N = N + excessConst N + excessSign N := by
    conv_lhs => rw [hkey]
    rw [← mul_assoc, mul_comm (K.card : ℝ) p, hpK, one_mul]
  have hsize : ∀ S ∈ K, S ≠ ∅ →
      2 * (S.card : ℝ) - N = excessConst N + excessSign N * (-1) ^ S.card := fun S hS hS0 =>
    (hflat S (by simpa [hcK, codeLaw, hS] using hKpos)).2 hS0
  have hcf := coeffs N
  refine ⟨K, k, hK0, hKcl, hcK, hk, fun h => ?_,
    ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun S hS hS0 => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rcases h with h | h <;> simp only [parityWeight, h] at hpX <;> norm_num at hpX <;> exact hpX
  · rw [(hcf.1 h).2.2.1, (hcf.1 h).2.2.2] at hMk
    have e : (K.card : ℝ) = N := by linarith
    have e' : K.card = N := by exact_mod_cast e
    rw [← e', hk]
  · rw [(hcf.2.1 h).2.2.1, (hcf.2.1 h).2.2.2] at hMk
    have e : (K.card : ℝ) * 2 = N + 3 := by linarith
    have e' : K.card * 2 = N + 3 := by exact_mod_cast e
    rw [pow_succ, ← hk]
    omega
  · rw [(hcf.2.2.1 h).2.2.1, (hcf.2.2.1 h).2.2.2] at hMk
    have e : (K.card : ℝ) * 2 = N + 2 := by linarith
    have e' : K.card * 2 = N + 2 := by exact_mod_cast e
    rw [pow_succ, ← hk]
    omega
  · rw [(hcf.2.2.2 h).2.2.1, (hcf.2.2.2 h).2.2.2] at hMk
    have e : (K.card : ℝ) = N + 1 := by linarith
    have e' : K.card = N + 1 := by exact_mod_cast e
    rw [← hk, e']
  · have hs := hsize S hS hS0
    rw [(hcf.1 h).2.2.1, (hcf.1 h).2.2.2] at hs
    have e : 2 * (S.card : ℝ) = N + 1 - (-1) ^ S.card := by linarith
    exact_mod_cast e
  · have hs := hsize S hS hS0
    rw [(hcf.2.1 h).2.2.1, (hcf.2.1 h).2.2.2] at hs
    have e : 2 * (S.card : ℝ) = N + 2 + (-1) ^ S.card := by linarith
    exact_mod_cast e
  · have hs := hsize S hS hS0
    rw [(hcf.2.2.1 h).2.2.1, (hcf.2.2.1 h).2.2.2] at hs
    have e : 2 * (S.card : ℝ) = N + 2 := by linarith
    exact_mod_cast e
  · have hs := hsize S hS hS0
    rw [(hcf.2.2.2 h).2.2.1, (hcf.2.2.2 h).2.2.2] at hs
    have e : 2 * (S.card : ℝ) = N + 1 := by linarith
    exact_mod_cast e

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
