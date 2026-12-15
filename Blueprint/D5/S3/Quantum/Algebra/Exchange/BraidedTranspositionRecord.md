# Pair Records on Three Two-Level Cells

## Abstract

Braided exchanges: axes, chirality and pair records, with antisymmetry equivalences.

Let s and t be elements of a ring with 3 invertible. Put P = (s + t + s t s)/3, Q = 1 - P, x = s - P, y = t - P, z = s t s - P and k = x y - y x. A braided pair satisfies s² = 1, t² = 1 and s t s = t s t. The antisymmetry condition is 1 + s t + t s = s + t + s t s, i.e. the antisymmetrizer 1 - s - t - s t s + s t + t s vanishes. On three two-level cells the exchange operators of cells (1,2) and (2,3) satisfy all four conditions because three two-dimensional factors carry no totally antisymmetric tensor. The source is https://github.com/the-omega-institute/trureturing-books/issues/10592 . Each theorem assumes only what it uses.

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

With 2 also invertible, let T = (1 + s)/2 and N = (1 - s)/2 and record by u ↦ T u T + N u N. If s² = 1, then for every t the record keeps x and P, sends y and z to -x/2 and sends k to 0. The condition s² = 1 is needed: in the rationals s = 0, t = 1 gives x = -1/3 while the record sends x to x/2.

**Theorem 1.3 (Absorbing symmetrizer).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_absorbing_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_absorbing_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a braided pair, P is idempotent and P s = s P = P, P t = t P = P and P (s t s) = (s t s) P = P if and only if the antisymmetry condition holds.

**Theorem 1.4 (Three axes).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_relations_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_relations_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a braided pair, x² = y² = z² = Q and x y + y x = y z + z y = z x + x z = -Q if and only if the antisymmetry condition holds. Then the axes behave like three coplanar unit vectors at 120 degrees.

**Theorem 1.5 (Chirality).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a braided pair, k = s t - t s and k anticommutes with each of x, y and z. The antisymmetry condition is not used.

**Theorem 1.6 (Square of the chirality).**

Lean statement: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_sq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_sq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a braided pair, k² = -3 Q if and only if the antisymmetry condition holds.

None of the four conditions follows from the other three, and dropping any one breaks the conclusions above. All examples are in the rationals. For s = 1, t = -1 only the braid relation fails; the antisymmetry condition holds but P = -1/3 is not idempotent. For s = t = -1 only the antisymmetry condition fails, and P = -1 is not idempotent. For s = 0, t = 1 only s² = 1 fails; the antisymmetry condition holds but P = 1/3 is not idempotent. For s = 1, t = 0 only t² = 1 fails; the antisymmetry condition holds but P = 1/3 is not idempotent.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_relations_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.axes_sum`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_relations`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.chir_sq_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.pinch_relations`
- Truth anchor: `D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.sym_absorbing_iff`
