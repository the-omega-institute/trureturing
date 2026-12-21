# Adjacency words and the weak graph threshold

## Abstract

Adjacency words and the weak graph threshold.

**Theorem 1.1 (thresholdLanguage_encode_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/UniDomination/AdjacencyEncoding.thresholdLanguage_encode_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/UniDomination/AdjacencyEncoding.thresholdLanguage_encode_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The codec writes the vertex count in unary and then the row-major adjacency matrix. On a valid encoded graph, language membership is equivalent to the weak real comparison.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/UniDomination/AdjacencyEncoding.thresholdLanguage_encode_iff`
- Dependency: [D5/S3/Combinatorics/Graph/UniDomination/PolarityValue](PolarityValue.md)
