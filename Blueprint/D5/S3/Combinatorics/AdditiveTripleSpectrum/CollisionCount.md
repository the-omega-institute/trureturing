# Counting linear maps with a prescribed equality pattern

## Abstract

Ranks of difference rows determine the exact number of linear maps realizing a prescribed equality partition.

The counted maps go from a finite-dimensional ZMod 3 vector space E of dimension D to Fin n → ZMod 3.

**Theorem 1.1 (Counting maps that annihilate a set of rows).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_annihilatingRows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_annihilatingRows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the span of the required zero rows has dimension r, there are 3^(n(D − r)) linear maps that send all those rows to zero. Each map factors through the quotient by the row span, whose dimension is D − r.

**Theorem 1.2 (Inclusion–exclusion for forbidden coincidences).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_annihilatingRows_avoiding`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_annihilatingRows_avoiding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Impose a set Q of zero rows and index the rows that must have nonzero image by a finite set P. For each subset S of P, take the rank r(S) of Q together with the rows indexed by S. The integer cardinality is the sum over S of (−1)^|S| times 3^(n(D − r(S))). Repeated rows can occur at different indices.

**Definition 1.3 (Exact equality pattern).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.EqualityPattern`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.EqualityPattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given an indexed family of points, two point images agree under the linear map exactly when the two indices belong to the same block of the given setoid.

**Definition 1.4 (Rank expression for a finite partition).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.patternRankCount`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.patternRankCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite index type, the zero rows are all point differences within blocks. The nonvanishing rows are differences of chosen representatives, indexed by all ordered pairs of distinct blocks. The integer expression sums the signed rank terms over subsets of these ordered pairs. Opposite orientations describe the same collision event.

**Theorem 1.5 (Exact number of realizing maps).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_equalityPattern`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_equalityPattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite index type and a finite-dimensional E, the number of linear maps whose image equalities agree exactly with the partition, cast to the integers, equals the rank expression.

**Theorem 1.6 (Rank positivity characterizes realizability).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.patternRankCount_pos_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.patternRankCount_pos_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same finiteness hypotheses, the rank expression is positive exactly when one linear map realizes the full equality pattern.

## References

- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.EqualityPattern`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_annihilatingRows`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_annihilatingRows_avoiding`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.natCard_equalityPattern`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.patternRankCount`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.patternRankCount_pos_iff`
