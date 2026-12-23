# Pair Records on Three Two-Level Cells

## Abstract

Braided exchanges: axes, chirality and pair records in closed form.

Let s and t be elements of a ring with 3 invertible. Put P = (s + t + s t s)/3, B = 1 + s t + t s, x = s - P, y = t - P, z = s t s - P and k = x y - y x. A braided pair satisfies s² = 1, t² = 1 and s t s = t s t. The antisymmetry condition is 1 + s t + t s = s + t + s t s, i.e. the antisymmetrizer 1 - s - t - s t s + s t + t s vanishes. On three two-level cells the exchange operators of cells (1,2) and (2,3) satisfy all four conditions because three two-dimensional factors carry no totally antisymmetric tensor. The source is https://github.com/the-omega-institute/trureturing-books/issues/10592 . Each theorem below assumes only the conditions it names. All scalar examples are in the rationals.

**Theorem 1.1 (Sum of the axes).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all s and t, x + y + z = 0.

**Theorem 1.2 (Pair record).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.pinch_relations`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.pinch_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With 2 also invertible, let T = (1 + s)/2 and N = (1 - s)/2 and record by u ↦ T u T + N u N. If s² = 1, then for every t the record keeps x and P, sends y and z to -x/2 and sends k to 0. The proof uses s (s + t + s t s) = B = (s + t + s t s) s. The condition s² = 1 is needed: s = 0, t = 1 gives x = -1/3 while the record sends x to x/2.

**Theorem 1.3 (Absorption by the first exchange).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_s`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_s` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If s² = 1, then P s = s P = B/3. The condition is needed: s = 0, t = 1 gives P s = 0 and B/3 = 1/3.

**Theorem 1.4 (Absorption by the second exchange).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_t`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_t` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If t² = 1 and s t s = t s t, then P t = t P = B/3. Both conditions are needed: s = 1, t = 0 breaks only t² = 1 and gives P t = 0, B/3 = 1/3; s = 1, t = -1 breaks only the braid relation and gives P t = 1/3, B/3 = -1/3. The condition s² = 1 is not used: s = 0, t = 1 satisfies the conclusion.

**Theorem 1.5 (Absorption by the third exchange and idempotence).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_braided`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_braided` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a braided pair, P (s t s) = (s t s) P = P² = B/3.

**Theorem 1.6 (Three axes).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a braided pair, x² = y² = z² = 1 - B/3 and x y + y x = y z + z y = z x + x z = -(1 - B/3).

**Theorem 1.7 (Chirality).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If s t s = t s t and s² = 1 or t² = 1, then k = s t - t s and k anticommutes with each of x, y and z. The braid relation is needed: s = diag(1, -1) and the 2 × 2 swap t are involutions without the braid relation, and there k ≠ s t - t s. One involution is needed: the reduced Burau matrices s = [[-2, 1], [0, 1]] and t = [[1, 0], [2, -2]] satisfy the braid relation with s² ≠ 1 and t² ≠ 1, and there all four conclusions fail.

**Theorem 1.8 (Chirality from two involutions).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_anticomm_of_involutions`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_anticomm_of_involutions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If s² = 1 and t² = 1, then k anticommutes with each of x, y and z; the braid relation is not used. With the previous result, the three anticommutators hold whenever at least two of the three relations hold. No single relation suffices. s = diag(1, -1) and the 2 × 2 swap t satisfy only the two involutions, and the anticommutators hold. The Burau matrices above satisfy only the braid relation, and all three fail. s = diag(1, -1) and t = [[1, 1], [1, 1]] satisfy only s² = 1, and all three fail; exchanging the two matrices gives a pair that satisfies only t² = 1, and again all three fail.

**Theorem 1.9 (Square of the chirality).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_mul_self`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_mul_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a braided pair, k² = -3 (1 - B/3) = s t + t s - 2.

Each of the three relations is needed for every conclusion of sym_mul_braided, axes_mul and chir_mul_self. s = 1, t = -1 breaks only the braid relation, s = 0, t = 1 breaks only s² = 1 and s = 1, t = 0 breaks only t² = 1; in each case every one of these closed forms fails. The antisymmetry condition is not used: s = t = -1 breaks only that condition and satisfies every closed form.

Since 3 is invertible, B/3 = P holds exactly when the antisymmetry condition holds. For a braided pair this one cancellation step turns the closed forms into projection identities: P² = P, x² = 1 - P and k² = -3 (1 - P) each hold exactly when the antisymmetry condition holds. The step is a remark here and is not stated as a separate theorem. When the condition holds, P is idempotent and absorbed on both sides by s, t and s t s, the axes square to Q = 1 - P with pairwise anticommutators -Q, and k² = -3 Q.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_mul`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_sum`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_anticomm_of_involutions`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_mul_self`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.pinch_relations`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_braided`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_s`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_mul_t`
