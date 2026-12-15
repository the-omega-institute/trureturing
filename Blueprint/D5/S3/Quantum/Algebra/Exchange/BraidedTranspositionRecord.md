# Pair Records on Three Two-Level Cells

## Abstract

Braided exchanges with vanishing antisymmetrizer give three axes and pair records.

Let s and t be elements of a ring with s² = t² = 1, s t s = t s t and 1 + s t + t s = s + t + s t s, so that the antisymmetrizer 1 - s - t - s t s + s t + t s vanishes. On three two-level cells the exchange operators of cells (1,2) and (2,3) satisfy these relations because three two-dimensional factors carry no totally antisymmetric tensor. With 3 invertible, P = (s + t + s t s)/3 and Q = 1 - P. The three axes are x = s - P, y = t - P and z = s t s - P, and the chirality is k = x y - y x. The source is https://github.com/the-omega-institute/trureturing-books/issues/10592 . Each hypothesis is needed: in the rationals s = 1, t = -1 satisfies every relation except the braid relation, and s = t = -1 satisfies every relation except the vanishing antisymmetrizer; in both cases P² ≠ P.

**Theorem 1.1 (Absorbing symmetrizer).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_absorbing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_absorbing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

P is idempotent, and P s = s P = P, P t = t P = P and P (s t s) = (s t s) P = P. In particular P commutes with the three exchanges.

**Theorem 1.2 (Three axes).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_relations`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

x + y + z = 0, x² = y² = z² = Q, and x y + y x = y z + z y = z x + x z = -Q. Thus the axes behave like three coplanar unit vectors at 120 degrees.

**Theorem 1.3 (Chirality).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

k = s t - t s, k² = -3 Q, and k anticommutes with each of x, y and z.

**Theorem 1.4 (Pair record).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.pinch_relations`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.pinch_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With 2 also invertible, let T = (1 + s)/2 and N = (1 - s)/2 and record by u ↦ T u T + N u N. The record keeps x and P, sends y and z to -x/2 and sends k to 0.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_relations`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.pinch_relations`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_absorbing`
