/- GID: D5/S3/Quantum/AURICOmega/IntegerGramUnitFidelity
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/IntegerGramUnitFidelity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify rational reading pairs and attainable gaps for capped integer Gram weights. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Cast
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

/-!
Chapter 1 §1.3 of Omega Math uses two rational readouts to measure the resolution of integer Gram tests.

For a unit-diagonal three-point Gram form with first mutual reading one, capped integer
weights give three affine bounds on the remaining two readings. The absolute gap projection
for nonnegative unit readings has a sharp endpoint.

The sign estimates use only a strictly linearly ordered commutative ring. The
positive integer cap makes the three detecting weights admissible.
-/

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

-- When the signed weight sum is nonzero, its absolute value is at least one.
-- Complete the square and spend the remaining term on the gap contribution.
private theorem nonneg_of_positive_sum {n r z w : R}
    (hn : 1 ≤ n) (hr : 0 ≤ r) (hz : 0 ≤ 1 - z) (hw : -(1 - z) ≤ w) :
    0 ≤ n ^ 2 + r ^ 2 + 2 * r * (-n * z + w) := by
  have hsum : 0 ≤ n * (1 - z) + w := by
    have hscale := mul_le_mul_of_nonneg_right hn hz
    linarith only [hscale, hw]
  calc
    0 ≤ (n - r) ^ 2 + 2 * r * (n * (1 - z) + w) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hr) hsum)
    _ = _ := by ring

private theorem integer_gram_nonneg_of_nonneg_r (B : ℤ) {x y : R}
    (hyx : y ≤ x)
    (hgap : 2 * (B : R) * (x - y) ≤ 1)
    (htop : (B : R) * (x - y) ≤ 1 - y)
    (hbottom : (B : R) * (x - y) ≤ 1 + x)
    (p q r : ℤ) (hp : |p| ≤ B) (hq : |q| ≤ B) (hr : 0 ≤ r) :
    0 ≤ ((p : R) + (q : R)) ^ 2 + (r : R) ^ 2 +
      2 * (r : R) * ((p : R) * x + (q : R) * y) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa using sq_nonneg ((p : R) + (q : R))
  have hrR : (0 : R) ≤ (r : R) := by exact_mod_cast hr
  have hr1 : (1 : R) ≤ (r : R) := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
  have hrTwo : 0 ≤ 2 * (r : R) := mul_nonneg zero_le_two hrR
  have hd := sub_nonneg.mpr hyx
  have hpLower : -(B : R) ≤ (p : R) := by exact_mod_cast (abs_le.mp hp).1
  have hqUpper : (q : R) ≤ (B : R) := by exact_mod_cast (abs_le.mp hq).2
  have hpGap := mul_le_mul_of_nonneg_right hpLower hd
  have hqGap := mul_le_mul_of_nonneg_right (neg_le_neg hqUpper) hd
  have hB : (0 : R) ≤ (B : R) := by exact_mod_cast ((abs_nonneg _).trans hp)
  have hBd := mul_nonneg hB hd
  let m : ℤ := p + q
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hn : (1 : R) ≤ ((-m : ℤ) : R) := by
      exact_mod_cast (show (1 : ℤ) ≤ -m by omega)
    have hw : -(1 - y) ≤ (p : R) * (x - y) := by linarith only [htop, hpGap]
    have h := nonneg_of_positive_sum hn hrR (hBd.trans htop) hw
    push_cast [m] at h
    convert h using 1
    ring
  · have hmR : (p : R) + (q : R) = 0 := by exact_mod_cast hm
    have hrSq : (r : R) ≤ (r : R) ^ 2 := by
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hr1 hrR
    have hcross := mul_le_mul_of_nonneg_left hpGap hrTwo
    have hscaled := mul_le_mul_of_nonneg_left hgap hrR
    have h : 0 ≤ (r : R) ^ 2 + 2 * (r : R) * ((p : R) * (x - y)) := by
      linarith only [hrSq, hcross, hscaled]
    calc
      0 ≤ (r : R) ^ 2 + 2 * (r : R) * ((p : R) * (x - y)) := h
      _ = _ := by
        rw [hmR]
        have hqEq : (q : R) = -(p : R) := by linarith only [hmR]
        rw [hqEq]
        ring
  · have hn : (1 : R) ≤ (m : R) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have hw : -(1 - -x) ≤ -(q : R) * (x - y) := by linarith only [hbottom, hqGap]
    have h := nonneg_of_positive_sum hn hrR
      (show 0 ≤ 1 - -x by simpa only [sub_neg_eq_add] using hBd.trans hbottom) hw
    push_cast [m] at h
    convert h using 1
    ring

private theorem integer_gram_nonneg_iff_of_le (B : ℤ) (hB : 0 < B) {x y : R} (hyx : y ≤ x) :
    (∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
      0 ≤ ((p : R) + (q : R)) ^ 2 + (r : R) ^ 2 +
        2 * (r : R) * ((p : R) * x + (q : R) * y)) ↔
    2 * (B : R) * (x - y) ≤ 1 ∧ (B : R) * (x - y) ≤ 1 - y ∧
      (B : R) * (x - y) ≤ 1 + x := by
  constructor
  · intro hprobe
    have hBabs : |B| ≤ B := by rw [abs_of_pos hB]
    have hnegB : |-B| ≤ B := by simpa only [abs_neg] using hBabs
    have hBsub : |B - 1| ≤ B := abs_le.mpr ⟨by omega, by omega⟩
    have honeSub : |1 - B| ≤ B := abs_le.mpr ⟨by omega, by omega⟩
    have hone : |(1 : ℤ)| ≤ B := by
      rw [abs_one]
      omega
    -- The three sums of the first two weights are 0, -1, and 1.
    have hfirst := hprobe (-B) B 1 hnegB hBabs hone
    have hsecond := hprobe (-B) (B - 1) 1 hnegB hBsub hone
    have hthird := hprobe (1 - B) B 1 honeSub hBabs hone
    push_cast at hfirst hsecond hthird
    exact ⟨by linarith only [hfirst], by linarith only [hsecond], by linarith only [hthird]⟩
  · rintro ⟨hgap, htop, hbottom⟩ p q r hp hq _
    rcases le_total 0 r with hr | hr
    · exact integer_gram_nonneg_of_nonneg_r B hyx hgap htop hbottom p q r hp hq hr
    · have hneg := integer_gram_nonneg_of_nonneg_r B hyx hgap htop hbottom
        (-p) (-q) (-r) (by simpa only [abs_neg] using hp) (by simpa only [abs_neg] using hq)
        (neg_nonneg.mpr hr)
      push_cast at hneg
      convert hneg using 1
      ring

/-- With a positive integer cap, all bounded integer triples give a nonnegative Gram form
exactly when the absolute gap satisfies all three bounds. The readings are arbitrary.
At cap zero the test is automatic even for equal readings above one, where the second
bound fails. -/
theorem integer_gram_nonneg_iff (B : ℤ) (hB : 0 < B) (a b : ℚ) :
    (∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
      0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
        2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    2 * (B : ℚ) * |a - b| ≤ 1 ∧ (B : ℚ) * |a - b| ≤ 1 - min a b ∧
      (B : ℚ) * |a - b| ≤ 1 + max a b := by
  rcases le_total b a with hab | hab
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hab), min_eq_right hab, max_eq_left hab] using
      integer_gram_nonneg_iff_of_le B hB hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, min_eq_left hab, max_eq_right hab]
    have hordered := integer_gram_nonneg_iff_of_le B hB hab
    constructor
    · intro hprobe
      apply hordered.mp
      intro p q r hp hq hr
      simpa only [add_comm] using hprobe q p r hq hp hr
    · intro hfacets p q r hp hq hr
      simpa only [add_comm] using hordered.mpr hfacets q p r hq hp hr

/-- For nonnegative unit readings, the attainable absolute gaps satisfy
`0 ≤ d` and `2 * B * d ≤ 1`. Each such gap is realized by the readings `d` and `0`.
At cap zero, the unit interval itself bounds the possible gaps. -/
theorem exists_integer_gram_gap_iff (B : ℤ) (hB : 0 < B) (d : ℚ) :
    (∃ a b : ℚ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a - b| = d ∧
      ∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
        0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
          2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    0 ≤ d ∧ 2 * (B : ℚ) * d ≤ 1 := by
  constructor
  · rintro ⟨a, b, _, _, _, _, hgap, hprobe⟩
    rw [← hgap]
    exact ⟨abs_nonneg _, ((integer_gram_nonneg_iff B hB a b).mp hprobe).1⟩
  · rintro ⟨hd, hBd⟩
    have hB1 : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
    have hdB := mul_le_mul_of_nonneg_right hB1 hd
    have hd1 : d ≤ 1 := by linarith only [hd, hdB, hBd]
    have hBtop : (B : ℚ) * d ≤ 1 := by linarith only [hBd]
    refine ⟨d, 0, hd, hd1, le_rfl, zero_le_one, by simp [abs_of_nonneg hd], ?_⟩
    apply (integer_gram_nonneg_iff B hB d 0).mpr
    rw [sub_zero, abs_of_nonneg hd, min_eq_right hd, max_eq_left hd, sub_zero]
    exact ⟨hBd, hBtop, hBtop.trans (le_add_of_nonneg_right hd)⟩

end D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
