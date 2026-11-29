/- GID: D5/S3/Quantum/AURICOmega/IntegerGramUnitFidelity
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/IntegerGramUnitFidelity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify the reading pairs and gaps compatible with bounded integer Gram weights. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

/-!
Bounded integer Gram tests at unit fidelity on three points.
-/

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity


private theorem integer_gram_nonneg_of_nonneg_r (B : ℤ) {x y : ℚ}
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hyx : y ≤ x)
    (hgap : 2 * (B : ℚ) * (x - y) ≤ 1) (htop : (B : ℚ) * (x - y) ≤ 1 - y)
    (p q r : ℤ) (hp : |p| ≤ B) (hr : 0 ≤ r) :
    0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
      2 * (r : ℚ) * ((p : ℚ) * x + (q : ℚ) * y) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa using sq_nonneg ((p : ℚ) + (q : ℚ))
  have hr1 : (1 : ℤ) ≤ r := by omega
  have hr1Q : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr1
  have hrQ : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hrTwo : 0 ≤ 2 * (r : ℚ) := mul_nonneg (by norm_num) hrQ
  have hpLower : -(B : ℚ) ≤ (p : ℚ) := by exact_mod_cast (abs_le.mp hp).1
  have hcross := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpLower (sub_nonneg.mpr hyx)) hrTwo
  -- Separate the term involving the gap from the terms involving p + q.
  let m : ℤ := p + q
  calc
    0 ≤ (m : ℚ) ^ 2 + (r : ℚ) ^ 2 + 2 * (r : ℚ) * (m : ℚ) * y +
        2 * (r : ℚ) * ((p : ℚ) * (x - y)) := by
      by_cases hm : 0 ≤ m
      · have hmQ : (0 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        have hrSq : (r : ℚ) ≤ (r : ℚ) ^ 2 := by
          simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hr1Q hrQ
        have hmy := mul_nonneg (mul_nonneg hrTwo hmQ) hy
        have hscaled := mul_le_mul_of_nonneg_left hgap hrQ
        linarith only [sq_nonneg (m : ℚ), hrSq, hmy, hscaled, hcross]
      · let n : ℤ := -m
        have hn : 1 ≤ n := by
          dsimp [n]
          omega
        have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        have hbaseline : 2 * (r : ℚ) * (1 - y) ≤
            (m : ℚ) ^ 2 + (r : ℚ) ^ 2 + 2 * (r : ℚ) * (m : ℚ) * y := by
          calc
            _ ≤ ((n : ℚ) - (r : ℚ)) ^ 2 + 2 * (r : ℚ) * (n : ℚ) * (1 - y) := by
              have hscaled := mul_le_mul_of_nonneg_left hnQ
                (mul_nonneg hrTwo (sub_nonneg.mpr hy1))
              linarith only [sq_nonneg ((n : ℚ) - (r : ℚ)), hscaled]
            _ = _ := by
              push_cast [n]
              ring
        have hscaled := mul_le_mul_of_nonneg_left htop hrTwo
        linarith only [hbaseline, hscaled, hcross]
    _ = _ := by
      push_cast [m]
      ring

private theorem integer_gram_nonneg_iff_of_le (B : ℤ) (hB : 0 < B) {x y : ℚ}
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hyx : y ≤ x) :
    (∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
      0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
        2 * (r : ℚ) * ((p : ℚ) * x + (q : ℚ) * y)) ↔
    2 * (B : ℚ) * (x - y) ≤ 1 ∧ (B : ℚ) * (x - y) ≤ 1 - y := by
  constructor
  · intro hprobe
    have hBabs : |B| ≤ B := by rw [abs_of_pos hB]
    have hnegB : |-B| ≤ B := by simpa only [abs_neg] using hBabs
    have hBsub : |B - 1| ≤ B := by
      rw [abs_of_nonneg (by omega)]
      omega
    have hone : |(1 : ℤ)| ≤ B := by
      rw [abs_one]
      omega
    -- These probes have p + q equal to 0 and -1, respectively.
    have hfirst := hprobe (-B) B 1 hnegB hBabs hone
    have hsecond := hprobe (-B) (B - 1) 1 hnegB hBsub hone
    push_cast at hfirst hsecond
    exact ⟨by linarith only [hfirst], by linarith only [hsecond]⟩
  · rintro ⟨hgap, htop⟩ p q r hp _ _
    rcases le_total 0 r with hr | hr
    · exact integer_gram_nonneg_of_nonneg_r B hy hy1 hyx hgap htop p q r hp hr
    · have hneg := integer_gram_nonneg_of_nonneg_r B hy hy1 hyx hgap htop
        (-p) (-q) (-r) (by simpa only [abs_neg] using hp) (neg_nonneg.mpr hr)
      calc
        0 ≤ _ := hneg
        _ = _ := by
          push_cast
          ring

/-- For two rational readings in the unit interval, all integer vectors with weights bounded
in absolute value by the positive integer `B` have nonnegative Gram form exactly when the
absolute gap satisfies both displayed bounds. -/
theorem integer_gram_nonneg_iff (B : ℤ) (hB : 0 < B) (a b : ℚ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
      0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
        2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    2 * (B : ℚ) * |a - b| ≤ 1 ∧ (B : ℚ) * |a - b| ≤ 1 - min a b := by
  rcases le_total b a with hab | hab
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hab), min_eq_right hab] using
      integer_gram_nonneg_iff_of_le B hB hb hb1 hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, min_eq_left hab]
    have hordered := integer_gram_nonneg_iff_of_le B hB ha ha1 hab
    constructor
    · intro hprobe
      apply hordered.mp
      intro p q r hp hq hr
      simpa only [add_comm] using hprobe q p r hq hp hr
    · intro hfacets p q r hp hq hr
      simpa only [add_comm] using hordered.mpr hfacets q p r hq hp hr

/-- For a symmetric unit-diagonal three-point kernel with first mutual reading one,
the last two readings are `a` and `b`. The quadratic form uses integer weights
`p,q,r` with each absolute value bounded by the positive integer `B`.
The compatible absolute reading gaps are precisely the closed interval
from zero to `1 / (2 * B)`. -/
theorem exists_integer_gram_gap_iff (B : ℤ) (hB : 0 < B) (d : ℚ) :
    (∃ a b : ℚ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a - b| = d ∧
      ∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
        0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
          2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    0 ≤ d ∧ 2 * (B : ℚ) * d ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, ha1, hb, hb1, hgap, hprobe⟩
    have hfacets := (integer_gram_nonneg_iff B hB a b ha ha1 hb hb1).mp hprobe
    rw [← hgap]
    exact ⟨abs_nonneg _, hfacets.1⟩
  · rintro ⟨hd, hBd⟩
    have hB1 : (1 : ℤ) ≤ B := by omega
    have hB1Q : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB1
    have hdB := mul_le_mul_of_nonneg_right hB1Q hd
    have hd1 : d ≤ 1 := by linarith only [hd, hdB, hBd]
    have hBtop : (B : ℚ) * d ≤ 1 := by linarith only [hBd]
    refine ⟨d, 0, hd, hd1, le_rfl, zero_le_one, by simp [abs_of_nonneg hd], ?_⟩
    apply (integer_gram_nonneg_iff B hB d 0 hd hd1 le_rfl zero_le_one).mpr
    simpa only [sub_zero, abs_of_nonneg hd, min_eq_right hd] using And.intro hBd hBtop

end D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
