# Exact matrix-entry height under removal of numerator factors

## Abstract

Exact matrix-entry height under removal of Klein64 retention numerator factors.

**Theorem 1.1 (The signed cross-sheet matrix entry).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.cross_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.cross_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For tag zero on each of the two sheets, the actual cross-sheet matrix entry is the signed horizontal output coordinate divided by eight.

**Theorem 1.2 (Height-preserving bijection for ramified and inert factors).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.numerator_height_equivalence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.numerator_height_equivalence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a, b and q be positive integers, with b coprime to q and supported on two and primes congruent to three modulo four. At each exact matrix-entry height, multiplication of the signed horizontal coordinate by b gives a bijection from the least-even-payload-two set at retention a/q to that at retention ba/q. Division by b is its inverse, the vertical axis is fixed, and the signed coherence integer scales by b. Both the open and closed ellipse are included.

**Theorem 1.3 (A strict example for the split factor five).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_lowers_height`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_lowers_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At retentions one sixth and five sixths, the respective open-ellipse points have signed coordinates one tenth and one half. Both vertical coordinates are zero. Their exact matrix-entry heights are eighty and sixteen.

**Theorem 1.4 (Five does not preserve all matrix-entry heights).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The concrete pair refutes preservation of the same exact matrix-entry height when a positive retention is multiplied by five and the resulting retention is at most one.

At each pole on the closed vertical axis, the frozen MatrixEntryHeight.exact_height gives height four at payload two. The coherence deficit is zero there, so the two poles are excluded from the open ellipse.

The source is Removing inert and ramified numerator factors at every matrix height, in numerator-bad-factor-reduction.md at revision 4ea293cb64e95e1488cffada95ab3b104c3ef127. See formalization request 1621.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.cross_entry`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.numerator_height_equivalence`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_lowers_height`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_refutation`
- Dependency: [D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64MatrixEntryHeight](Klein64MatrixEntryHeight.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage](Klein64PayloadGramImage.md)
