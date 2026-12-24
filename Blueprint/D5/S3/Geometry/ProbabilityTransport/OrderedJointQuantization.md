# Ordered joint quantization

## Abstract

Representatives from the original readout graph give one finite coupling with two distortion bounds.

**Theorem 1.1 (Finite graph coupling on original sites).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/OrderedJointQuantization.exists_geometric_graph`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/OrderedJointQuantization.exists_geometric_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a finite measure be carried by a measurable set of positive times. The real readout is measurable and integrable on the source. The central set consists of allowed points in both the time and readout windows. Use N ≥ 1 geometric time cells starting at a positive time with endpoint ratio q squared, q ≥ 1, and M ≥ 1 readout cells of equal width. For strictly increasing cuts, assign each internal endpoint to the cell starting there and include both outer endpoints. Coincident cuts assign the singleton window to the last cell. Negative readout width gives an empty window.

A measurable map selects one original allowed time in each occupied joint cell and uses one fixed allowed time on the complement of the central set. Reversing the readout indices when necessary puts them in nondecreasing order across strictly increasing time indices. This order across distinct time cells is the premise on the occupied pairs. The sum of the two indices is injective on the occupied cells, giving at most N + M − 1 central representatives and at most one additional site.

The graph coupling has the source and its atomic image as marginals. Inside the central set, relative time distortion is at most 1 − 1/q squared and readout distortion is at most the bin width. On the complement, use the actual relative distance to the fixed allowed site and the absolute difference from its readout. Integrating gives both bounds for the same coupling and the same finite site set.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/OrderedJointQuantization.exists_geometric_graph`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/GeometricSurvivalQuantization](GeometricSurvivalQuantization.md)
