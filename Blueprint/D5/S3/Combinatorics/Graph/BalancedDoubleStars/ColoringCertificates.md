# Normalizing an avoiding coloring

## Abstract

Ordering and clause semantics for colorings that avoid the balanced double star.

**Theorem 1.1 (Reduction to normalized colorings).**

$$\forall a \in \mathbb{N},\; (\forall chi \in \operatorname{Coloring}\left(a\right),\; \operatorname{Bad}\left(chi\right)\Rightarrow \operatorname{SwapOrder}\left(chi\right)\Rightarrow \operatorname{ColorPrecedence}\left(chi\right)\Rightarrow False)\Rightarrow \forall chi \in \operatorname{Coloring}\left(a\right),\; \operatorname{Bad}\left(chi\right)\Rightarrow False$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates.exclude_of_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An avoiding coloring fails the center-pair criterion for every color and pair. Take a lexicographically least edge string among the avoiding colorings. Relabeling vertices or colors preserves avoidance. Comparing the least string with its transpositions orders the incident color sequences of two vertices and places the first occurrence of each color before those of larger colors. The edge labels, degree counters and common-neighbor tests then give a valuation for the finite coloring clauses.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates.exclude_of_normalized`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases](SmallLeafCases.md)
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9K33ReplayBatches](../HypercubeCritical/ComponentBoundary/Placement/Q9K33ReplayBatches.md)
