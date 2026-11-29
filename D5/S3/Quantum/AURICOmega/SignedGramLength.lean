/- GID: D5/S3/Quantum/AURICOmega/SignedGramLength
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/SignedGramLength
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify three-point unit-fidelity Gram tests under a total signed sample-length cap. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.SignedGramLength

private theorem gram_nonneg_of_nonneg_last (N p q r : ℤ) (hr : 0 ≤ r)
    (hcap : |p| + |q| + |r| ≤ N) (a b : ℚ) (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (heven : 2 * (((N - 1) / 2 : ℤ) : ℚ) * (a - b) ≤ 1)
    (hodd : ((N / 2 : ℤ) : ℚ) * (a - b) ≤ 1 - b) :
    0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
      2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b) := by
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · simp [← hr0, sq_nonneg]
  have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ r)
  have hrq : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hdiff : 0 ≤ a - b := sub_nonneg.mpr hab
  have hcoeff : q - p + r ≤ N := by
    have hp := neg_le_abs p
    have hq := le_abs_self q
    rw [abs_of_nonneg hr] at hcap
    omega
  have hcross : (p : ℚ) * a + (q : ℚ) * b =
      ((p : ℚ) + (q : ℚ)) * b + (p : ℚ) * (a - b) := by ring
  rw [hcross]
  by_cases hm : 0 ≤ p + q
  · have hp : -p ≤ (N - 1) / 2 := by omega
    have hpq : (-(p : ℚ)) ≤ (((N - 1) / 2 : ℤ) : ℚ) := by exact_mod_cast hp
    have hmq : (0 : ℚ) ≤ (p : ℚ) + (q : ℚ) := by exact_mod_cast hm
    have hmix : -(1 / 2 : ℚ) ≤ ((p : ℚ) + (q : ℚ)) * b + (p : ℚ) * (a - b) := by
      nlinarith only [heven, mul_nonneg hmq hb, mul_le_mul_of_nonneg_right hpq hdiff]
    have hmul := mul_le_mul_of_nonneg_left hmix (show 0 ≤ 2 * (r : ℚ) by positivity)
    have hrsq := mul_le_mul_of_nonneg_right hr1 hrq
    nlinarith only [hmul, hrsq, sq_nonneg ((p : ℚ) + (q : ℚ))]
  · have hm1 : -(p + q) ≥ 1 := by omega
    have hp : -p ≤ N / 2 - (p + q) - 1 := by omega
    have hpq : -(p : ℚ) ≤ ((N / 2 : ℤ) : ℚ) - ((p : ℚ) + (q : ℚ)) - 1 := by
      exact_mod_cast hp
    have hmq : (1 : ℚ) ≤ -((p : ℚ) + (q : ℚ)) := by exact_mod_cast hm1
    have hroom := mul_le_mul_of_nonneg_right hmq (sub_nonneg.mpr ha)
    have hmix : (p : ℚ) + (q : ℚ) ≤ ((p : ℚ) + (q : ℚ)) * b + (p : ℚ) * (a - b) := by
      nlinarith only [hodd, hroom, mul_le_mul_of_nonneg_right hpq hdiff]
    have hmul := mul_le_mul_of_nonneg_left hmix (show 0 ≤ 2 * (r : ℚ) by positivity)
    nlinarith only [hmul, sq_nonneg ((p : ℚ) + (q : ℚ) + (r : ℚ))]

/-- With unit diagonal and unit mutual overlap, all three-point Gram tests subject to
an integer absolute-weight sum cap pass exactly when the two displayed bounds hold.
An integer coefficient of magnitude `m` corresponds to `m` signed unit-weight copies
of its point in a repeated sample. -/
theorem gram_nonneg_iff (N : ℤ) (hN : 2 ≤ N) (a b : ℚ)
    (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) :
    (∀ p q r : ℤ, |p| + |q| + |r| ≤ N →
      0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
        2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    2 * (((N - 1) / 2 : ℤ) : ℚ) * (a - b) ≤ 1 ∧
      ((N / 2 : ℤ) : ℚ) * (a - b) ≤ 1 - b := by
  constructor
  · intro h
    have hB : 0 ≤ (N - 1) / 2 := by omega
    have hC : 0 ≤ N / 2 - 1 := by omega
    have hcapEven : |-((N - 1) / 2)| + |(N - 1) / 2| + |(1 : ℤ)| ≤ N := by
      rw [abs_neg, abs_of_nonneg hB, abs_one]
      omega
    have hcapOdd : |-(N / 2)| + |N / 2 - 1| + |(1 : ℤ)| ≤ N := by
      rw [abs_neg, abs_of_nonneg (by omega : 0 ≤ N / 2), abs_of_nonneg hC, abs_one]
      omega
    have heven := h (-((N - 1) / 2)) ((N - 1) / 2) 1 hcapEven
    have hodd := h (-(N / 2)) (N / 2 - 1) 1 hcapOdd
    push_cast at heven hodd
    exact ⟨by nlinarith only [heven], by nlinarith only [hodd]⟩
  · rintro ⟨heven, hodd⟩ p q r hcap
    by_cases hr : 0 ≤ r
    · exact gram_nonneg_of_nonneg_last N p q r hr hcap a b hb hab ha heven hodd
    · have hcapNeg : |-p| + |-q| + |-r| ≤ N := by simpa only [abs_neg] using hcap
      have h := gram_nonneg_of_nonneg_last N (-p) (-q) (-r) (by omega) hcapNeg
        a b hb hab ha heven hodd
      push_cast at h
      nlinarith only [h]

end D5.S3.Quantum.AURICOmega.SignedGramLength
