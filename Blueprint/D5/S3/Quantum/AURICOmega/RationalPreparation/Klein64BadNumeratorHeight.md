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

Let a, b and q be positive integers, with b coprime to q and supported on two and primes congruent to three modulo four. At each exact matrix-entry height, multiplication of the signed horizontal coordinate by b gives a bijection from the least-even-payload-two set at retention a/q to that at retention ba/q. Division by b is its inverse, the vertical axis is fixed, and the signed cross-sheet entry at tag zero times the exact height is an integer that scales by b. Both the open and closed ellipse are included.

The split factor five gives a strict example. At retentions one sixth and five sixths, the signed horizontal coordinates are one tenth and one half, and the vertical coordinate is zero. The existing Klein64PayloadGramImage.pure_image_classification gives payload two because the deficit is sixteen twenty-fifths, the square of four fifths. The primitive coordinate denominators are ten and two, and the existing Klein64MatrixEntryHeight.exact_height gives the matrix-entry heights eighty and sixteen.

At each pole on the closed vertical axis, the frozen MatrixEntryHeight.exact_height gives height four at payload two. The coherence deficit is zero there, so the two poles are excluded from the open ellipse.

The source is Removing inert and ramified numerator factors at every matrix height, in numerator-bad-factor-reduction.md at revision 4ea293cb64e95e1488cffada95ab3b104c3ef127. See formalization request 1621.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.cross_entry`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.numerator_height_equivalence`
- Dependency: [D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceNumerator](Klein64CoherenceNumerator.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceResolution](Klein64CoherenceResolution.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64MatrixEntryHeight](Klein64MatrixEntryHeight.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage](Klein64PayloadGramImage.md)
