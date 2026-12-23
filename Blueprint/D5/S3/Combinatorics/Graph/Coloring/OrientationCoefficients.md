# Chromatic coefficients of tree orientations

## Abstract

Covers recover the tree edges.

**Theorem 1.1 (The coefficient at the edge count).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall D \in \operatorname{Orientation}\left(G\right),\; \operatorname{chromaticCoefficients}\left(D, \operatorname{edgeCount}\left(G\right)\right) = \operatorname{strictCoefficients}\left(D\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients.top_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the edge count every arc must be an ascent. The corresponding colorings increase along every oriented edge.

**Theorem 1.2 (Detecting an outward orientation).**

$$\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall H \in \operatorname{SimpleGraph}\left(W\right),\; \operatorname{IsTree}\left(G\right) \Rightarrow \left(\operatorname{IsTree}\left(H\right) \Rightarrow \left(\forall r \in V,\; \forall E \in \operatorname{Orientation}\left(H\right),\; \operatorname{chromaticCoefficients}\left(\operatorname{away}\left(G, r\right)\right) = \operatorname{chromaticCoefficients}\left(E\right) \Rightarrow \left(\exists s \in W,\; \left(\forall b \in W,\; \operatorname{IsSource}\left(E, b\right) \Leftrightarrow b = s\right) \land \left(E = \operatorname{away}\left(H, s\right) \land \operatorname{strictCoefficients}\left(\operatorname{away}\left(G, r\right)\right) = \operatorname{strictCoefficients}\left(E\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients.matching_orientation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of the coefficient tables gives equal vertex counts by summing the color exponents. Both graphs are trees, so the edge counts agree. The largest first-color exponent in the top ascent coefficient identifies the unique source of the matching orientation. Every vertex is reached from that source.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients.matching_orientation`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients.top_coefficient`
