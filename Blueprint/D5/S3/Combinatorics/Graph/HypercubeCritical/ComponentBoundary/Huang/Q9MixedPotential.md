# Mixed facets of the nine-cube

## Abstract

Potential bounds for signed triangle fillings

**Theorem 1.1 (Two core axes give a potential difference).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.mixed_column_two_core`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.mixed_column_two_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two mixed facets of a sorted triangle with two core axes carry opposite coefficients. Their pairing is the difference of the potential values on the two actual mixed masks.

**Theorem 1.2 (The potential gives a filling budget).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.weighted_mixed_potential_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.weighted_mixed_potential_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjunction moves the signed lower boundary to the potential. A two-sided bound on each allowed triangle column bounds the pairing by the costs of the occupied triangles.

**Theorem 1.3 (One heptagon chart needs three triangles).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.heptagon_two_triangle_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.heptagon_two_triangle_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The contact triangles determine the mixed residual. A fixed integer potential pairs with that residual to give three. The verified column bounds require at least three zero-contact triangles and rule out the chart's budget of two.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.heptagon_two_triangle_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.mixed_column_two_core`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.weighted_mixed_potential_bound`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit](Q9IntegerBallOrbit.md)
