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
public import OmegaMath.Geometry.IntegerGramUnitFidelity

/-!
Publication references for chapter 1 §1.3 of the Omega Math book.
-/

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

/-- Chapter 1 §1.3 uses this criterion to classify specified pairs of rational readings.
The three bounds detect all violations of the capped integer Gram test. -/
theorem integer_gram_nonneg_iff (B : ℤ) (hB : 0 < B) (a b : ℚ) :
    (∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
      0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
        2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    2 * (B : ℚ) * |a - b| ≤ 1 ∧ (B : ℚ) * |a - b| ≤ 1 - min a b ∧
      (B : ℚ) * |a - b| ≤ 1 + max a b :=
  Omega.Geometry.IntegerGramUnitFidelity.integer_gram_nonneg_iff B hB a b

/-- Chapter 1 §1.3 uses this projection to determine which gaps can be realized by some
pair of nonnegative unit readings. For positive `B` the upper endpoint is `1 / (2 * B)`. -/
theorem exists_integer_gram_gap_iff (B : ℤ) (hB : 0 < B) (d : ℚ) :
    (∃ a b : ℚ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a - b| = d ∧
      ∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
        0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
          2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    0 ≤ d ∧ 2 * (B : ℚ) * d ≤ 1 :=
  Omega.Geometry.IntegerGramUnitFidelity.exists_integer_gram_gap_iff B hB d

end D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
