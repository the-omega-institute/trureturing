# Finite edge labeling by table item quotas

## Abstract

Vertex and complementary edge quotas preserve the weighted sum over edge labelings.

Fix an orientation of each edge and let the labels range from zero through k. An item is a vertex and a row of its table of incident edge labels. Each vertex column requires one item at that vertex. Each edge column requires total k, with contributions a and k minus b from its tail and head rows respectively.

The alphabet bound makes the complementary contribution an ordinary natural subtraction. The quota holds exactly when the endpoint labels agree. A satisfying item set therefore reconstructs one edge labeling, and restricting the label assignment at each vertex recovers the original items. Isolated vertices have the empty local row.

**Theorem 1.1 (The weighted sums over both witness sets agree).**

$$\sum_{\sigma}\prod_{v}w(v,\sigma_{v})=\sum_{S}\prod_{i\in S}w(i)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/EdgeLabelQuotas.weighted_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here the left sum is over edge labelings and the right sum is over feasible item sets. The equivalence preserves the product of weights because it maps each global labeling to its distinct vertex rows. Taking independent indeterminates as weights gives the finite table encoding of the graph state-sum polynomial.

The polynomial substitution from realized disks, the circuit verifier and the circuit lower bounds require additional arguments.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/EdgeLabelQuotas.weighted_sum`
