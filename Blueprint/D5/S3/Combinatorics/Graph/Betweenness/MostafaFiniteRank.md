# The finite midrank inequality

## Abstract

Finite midranks and the covariance estimate for leaf and hub classes.

**Definition 1.1 (Ascending midrank).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.midrank`

*Formalization.* `D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.midrank` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rank is one half of one plus twice the number of strictly lower scores plus the number of equal scores. The latter count includes the vertex.

**Theorem 1.2 (Positive lower bound for the rank dot product).**

$$0 < n \cdot \left(l - h\right) \cdot \left(n - z\right) + h \cdot \left(n - l\right) \cdot \left(z + 1\right) \land n \cdot \left(l - h\right) \cdot \left(n - z\right) + h \cdot \left(n - l\right) \cdot \left(z + 1\right) \le \sum_{v} X(v) \cdot Y(v)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.finite_rank_inequality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All degrees are positive, the leaves outnumber or equal the hubs, and at least one leaf exists. The scores are nonnegative, zero on leaves and positive on hubs, with at least one positive score. Here n, l, h and z count all vertices, leaves, hubs and zeros. The shifted doubled centered ranks X and Y have zero degree-two contribution.

**Theorem 1.3 (Positive Spearman correlation from the finite rank hypotheses).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.spearman_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.spearman_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dot product of the shifted doubled ranks is four times the centered midrank dot product. Its positivity gives positive centered sums of squares, positive real square-root denominator and positive correlation.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.finite_rank_inequality`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.midrank`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank.spearman_pos`
