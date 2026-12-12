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

Adjunction moves the signed lower boundary to the potential. For a ternary filling supported on rank-three masks with no occupied pair facet, a two-sided bound on each allowed triangle column bounds the pairing by the costs of the occupied triangles.

**Definition 1.3 (The two-triangle completion claim).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The closed proposition claim asserts the existence of a ternary filling f supported on rank-three masks, with no occupied heptagon pair facet on any selected triangle, such that lowerBoundary f + lowerBoundary heptagonContacts is zero on every mixed row and fillingCost (fun _ => 1) f is at most two.

**Theorem 1.4 (One heptagon chart needs three triangles).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.heptagon_two_triangle_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.heptagon_two_triangle_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact refutation is heptagon_two_triangle_obstruction : ¬ claim. Eliminating the existential gives a ternary rank-three filling with no occupied heptagon pair facet and cost at most two. Cancellation of the contact boundary fixes its mixed residual. A fixed integer potential pairs with that residual to give three. The weighted mixed potential bound therefore gives cost at least three, contradicting the claimed budget. This refutes this specified contact chart; it makes no assertion about all heptagon charts.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.heptagon_two_triangle_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.mixed_column_two_core`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.weighted_mixed_potential_bound`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit](Q9IntegerBallOrbit.md)
