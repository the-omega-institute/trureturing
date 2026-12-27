# Two-query identification of coordinate-affine extensions

## Abstract

Exact two-query identification for a class containing all coordinatewise affine maps.

**Definition 1.1 (The coordinatewise affine class).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.coordinateAffineMaps`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.coordinateAffineMaps` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over a field, each output coordinate applies a scalar affine map to the corresponding input coordinate. Constant maps are allowed at every coordinate. The class consists of the resulting functions on the full coordinate product.

**Definition 1.2 (Whole-point transcript).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.observe`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.observe` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each query selects a point and receives its full image. A deterministic passive protocol can use this image to choose what to ask next or to stop. The transcript records each query and its actual answer.

**Theorem 1.3 (When two evaluations suffice).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.two_queries_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.two_queries_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any field and coordinate type, take a class containing every coordinatewise affine map. It admits an injective transcript of length at most two on every actual run exactly when it is the coordinatewise affine class. That class is identified by the zero vector and the all-ones vector, which determine each scalar affine map.

In a strict extension, follow the first response of a map outside the base class. If the protocol stops there, a constant map gives the same response. Otherwise, the second query is fixed on this branch. When it changes every coordinate, interpolate the two observed values independently at each coordinate to match the extra map. If some coordinate repeats, a constant map and a map which varies only at that coordinate collide on both queries in the same branch. The actual-run budget makes the coincident transcripts complete.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.coordinateAffineMaps`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.observe`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.two_queries_iff`
- Dependency: [D5/S3/Algebra/FiniteRings/AffineOppositeRecovery](../../../Algebra/FiniteRings/AffineOppositeRecovery.md)
