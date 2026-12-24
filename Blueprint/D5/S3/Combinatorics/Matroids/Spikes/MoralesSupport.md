# Determinant support of the endpoint sign function

## Abstract

The spike signs have exactly the support of the six-column minors over the explicit field.

**Theorem 1.1 (Sparse expansion computes the determinant).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.sparseDet_eq_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.sparseDet_eq_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a commutative ring with decidable equality, the sparse expansion agrees with the determinant for every square matrix indexed by a finite initial segment. Expanding along the first row allows zero coefficients to be skipped.

**Theorem 1.2 (Support on increasing six-element choices).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.sorted_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.sorted_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every increasing list of six endpoints, the list sign is nonzero exactly when the corresponding minor over the sixteen-element field has nonzero determinant. The finite check uses the sparse determinant on the endpoint columns with parameters coded by 2, 3, 4, 5, 8 and 9.

**Theorem 1.3 (Support on every ordered six-tuple).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.minor_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.minor_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sorting a tuple of distinct endpoints preserves nonsingularity and preserves whether the sign vanishes. A repeated endpoint gives equal columns and a zero sign. This equivalence transfers determinant support to the basis test.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.minor_support`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.sorted_support`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.sparseDet_eq_det`
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesField](MoralesField.md)
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns](MoralesSigns.md)
