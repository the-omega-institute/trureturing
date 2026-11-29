/- GID: D5/S3/Quantum/AURICOmega/IntegerGramUnequalCap
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/IntegerGramUnequalCap
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Detect all integer Gram failures with unequal channel caps using three probes. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Field.Rat

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Cast
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

/-!
Integer tests of a three-point Gram form with different coordinate caps.
The third coefficient is unrestricted. Chapter 1 §1.3 compares which capped channel can
expose negative form values at fixed rational readings.
-/

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

-- This bounds the smaller cap after the signed sum of the two weights changes from 1 to n.
private theorem min_add_le_mul_min {A B n : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 1 ≤ n) :
    min A (B + n) ≤ n * min A (B + 1) := by
  rw [mul_min_of_nonneg _ _ (show 0 ≤ n by omega)]
  have hA' : A ≤ n * A := by simpa using mul_le_mul_of_nonneg_right hn hA
  have hB' : B ≤ n * B := by simpa using mul_le_mul_of_nonneg_right hn hB
  exact le_min ((min_le_left _ _).trans hA')
    ((min_le_right _ _).trans (by linarith only [hB']))

-- When the cap B is zero, A ≥ 1 forces the witness coordinate to be zero as well.
private theorem abs_min_add_one_sub_one_le {A B : ℤ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 1 ≤ A + B) : |min A (B + 1) - 1| ≤ B := by
  have hmin : 0 ≤ min A (B + 1) := le_min hA (by omega)
  have hupper := min_le_right A (B + 1)
  refine abs_le.mpr ⟨?_, by omega⟩
  by_cases hB1 : 1 ≤ B
  · omega
  · have hmin1 : 1 ≤ min A (B + 1) := le_min (by omega) (by omega)
    omega

private theorem inequalities_of_tests_at_one {P Q : ℤ} {x y : R}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : 1 ≤ P + Q)
    (htest : ∀ p q : ℤ, |p| ≤ P → |q| ≤ Q →
      0 ≤ ((p : R) + (q : R)) ^ 2 + 1 + 2 * ((p : R) * x + (q : R) * y)) :
    2 * (↑(min P Q) : R) * (x - y) ≤ 1 ∧
      (↑(min P (Q + 1)) : R) * (x - y) ≤ 1 - y ∧
      (↑(min Q (P + 1)) : R) * (x - y) ≤ 1 + x := by
  let t := min P Q
  let u := min P (Q + 1)
  let v := min Q (P + 1)
  have ht : 0 ≤ t := le_min hP hQ
  have hu : 0 ≤ u := le_min hP (by omega)
  have hv : 0 ≤ v := le_min hQ (by omega)
  have hfirst := htest (-t) t
    (by simpa only [abs_neg, abs_of_nonneg ht] using min_le_left P Q)
    (by simpa only [abs_of_nonneg ht] using min_le_right P Q)
  have hsecond := htest (-u) (u - 1)
    (by simpa only [abs_neg, abs_of_nonneg hu] using min_le_left P (Q + 1))
    (abs_min_add_one_sub_one_le hP hQ hPQ)
  have hthird := htest (1 - v) v
    (by rw [abs_sub_comm]; exact abs_min_add_one_sub_one_le hQ hP (by omega))
    (by simpa only [abs_of_nonneg hv] using min_le_left Q (P + 1))
  push_cast at hfirst hsecond hthird
  change 2 * (t : R) * (x - y) ≤ 1 ∧
    (u : R) * (x - y) ≤ 1 - y ∧ (v : R) * (x - y) ≤ 1 + x
  exact ⟨by linarith only [hfirst], by linarith only [hsecond], by linarith only [hthird]⟩

private theorem nonneg_of_nonneg_r {P Q : ℤ} {x y : R}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hyx : y ≤ x)
    (hgap : 2 * (↑(min P Q) : R) * (x - y) ≤ 1)
    (htop : (↑(min P (Q + 1)) : R) * (x - y) ≤ 1 - y)
    (hbottom : (↑(min Q (P + 1)) : R) * (x - y) ≤ 1 + x)
    (p q r : ℤ) (hp : |p| ≤ P) (hq : |q| ≤ Q) (hr : 0 ≤ r) :
    0 ≤ ((p : R) + (q : R)) ^ 2 + (r : R) ^ 2 +
      2 * (r : R) * ((p : R) * x + (q : R) * y) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa using sq_nonneg ((p : R) + (q : R))
  have hrR : (0 : R) ≤ (r : R) := Int.cast_nonneg hr
  have hrTwo : 0 ≤ 2 * (r : R) := mul_nonneg zero_le_two hrR
  have hd := sub_nonneg.mpr hyx
  obtain ⟨hpLower, hpUpper⟩ := abs_le.mp hp
  obtain ⟨hqLower, hqUpper⟩ := abs_le.mp hq
  rcases lt_trichotomy (p + q) 0 with hsum | hsum | hsum
  · let n := -(p + q)
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hpMin : -p ≤ min P (Q + n) := le_min (by omega) (by dsimp [n]; omega)
    have hpScaled : -(n * min P (Q + 1)) ≤ p := by
      have := hpMin.trans (min_add_le_mul_min hP hQ hn)
      omega
    have hpScaledR : -((n : R) * (↑(min P (Q + 1)) : R)) ≤ (p : R) := by
      exact_mod_cast hpScaled
    have htopScaled := mul_le_mul_of_nonneg_left htop (Int.cast_nonneg (by omega : 0 ≤ n))
    have hpGap := mul_le_mul_of_nonneg_right hpScaledR hd
    have hterm : 0 ≤ (n : R) * (1 - y) + (p : R) * (x - y) := by
      linarith only [htopScaled, hpGap]
    have hnR : (n : R) = -((p : R) + (q : R)) := by simp [n]
    calc
      0 ≤ ((n : R) - (r : R)) ^ 2 + 2 * (r : R) * ((n : R) * (1 - y) + (p : R) * (x - y)) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hrTwo hterm)
      _ = _ := by rw [hnR]; ring
  · have hpMin : -(min P Q) ≤ p := by
      have : -p ≤ min P Q := le_min (by omega) (by omega)
      omega
    have hpMinR : -(↑(min P Q) : R) ≤ (p : R) := by exact_mod_cast hpMin
    have hrOne : (1 : R) ≤ (r : R) := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
    have hrSq : (r : R) ≤ (r : R) ^ 2 := by
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hrOne hrR
    have hcross := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpMinR hd) hrTwo
    have hgapScaled := mul_le_mul_of_nonneg_left hgap hrR
    have hqR : (q : R) = -(p : R) := by exact_mod_cast (show q = -p by omega)
    calc
      0 ≤ (r : R) ^ 2 + 2 * (r : R) * ((p : R) * (x - y)) := by
        linarith only [hrSq, hcross, hgapScaled]
      _ = _ := by rw [hqR]; ring
  · let n := p + q
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hqMin : q ≤ min Q (P + n) := le_min hqUpper (by dsimp [n]; omega)
    have hqScaledR : (q : R) ≤ (n : R) * (↑(min Q (P + 1)) : R) := by
      exact_mod_cast hqMin.trans (min_add_le_mul_min hQ hP hn)
    have hbottomScaled :=
      mul_le_mul_of_nonneg_left hbottom (Int.cast_nonneg (by omega : 0 ≤ n))
    have hqGap := mul_le_mul_of_nonneg_right hqScaledR hd
    have hterm : 0 ≤ (n : R) * (1 + x) - (q : R) * (x - y) := by
      linarith only [hbottomScaled, hqGap]
    have hnR : (n : R) = (p : R) + (q : R) := by simp [n]
    calc
      0 ≤ ((n : R) - (r : R)) ^ 2 + 2 * (r : R) * ((n : R) * (1 + x) - (q : R) * (x - y)) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hrTwo hterm)
      _ = _ := by rw [hnR]; ring

/-- For ordered readings, the three unequal-cap inequalities characterize nonnegativity of
the Gram form on all integer triples with the first two coordinates bounded. -/
theorem integer_gram_unequal_cap_nonneg_iff (P Q : ℤ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hPQ : 1 ≤ P + Q) {x y : ℚ} (hyx : y ≤ x) :
    (∀ p q r : ℤ, |p| ≤ P → |q| ≤ Q →
      0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
        2 * (r : ℚ) * ((p : ℚ) * x + (q : ℚ) * y)) ↔
    2 * (↑(min P Q) : ℚ) * (x - y) ≤ 1 ∧
      (↑(min P (Q + 1)) : ℚ) * (x - y) ≤ 1 - y ∧
      (↑(min Q (P + 1)) : ℚ) * (x - y) ≤ 1 + x := by
  constructor
  · intro h
    apply inequalities_of_tests_at_one hP hQ hPQ
    intro p q hp hq
    simpa only [Int.cast_one, one_pow, mul_one] using h p q 1 hp hq
  · rintro ⟨hgap, htop, hbottom⟩ p q r hp hq
    rcases le_total 0 r with hr | hr
    · exact nonneg_of_nonneg_r hP hQ hyx hgap htop hbottom p q r hp hq hr
    · have hneg := nonneg_of_nonneg_r hP hQ hyx hgap htop hbottom (-p) (-q) (-r)
        (by simpa only [abs_neg] using hp) (by simpa only [abs_neg] using hq) (neg_nonneg.mpr hr)
      push_cast at hneg
      convert hneg using 1
      ring

end D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap
