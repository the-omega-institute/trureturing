# Attaining the Five-Row Rounding Bound

## Abstract

A radius-five rectangle attains the seven-thirds rounding loss and disproves the proposed two-unit bound.

**Theorem 1.1 (A rectangle attaining the loss).**

$$U=\frac{10}{3} \land P=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowSharpness.rectangle_loss_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take five axes with left margins all one, right margins (2,2,2,3,4), distance ten and radius five. The weights (1,1,1,2,3) have demand five. The five minimal positive sets are all three leaves with the weight-two axis, each pair of leaves with the weight-three axis, and the two heavier axes.

Write s for the sum of the leaves, d for the weight-two coordinate and e for the weight-three coordinate. The first and last scores sum to 2d. The three pair scores and the last score sum to 4e minus 2d. The leaves at five thirds and the heavier coordinates at ten thirds and five make every row score ten thirds, attaining the upper bound.

The compressed grid has nonnegative odd coordinates. A score at least three forces d to equal three and s to equal e. Each leaf must then be at most e minus three. Only e equal to five could allow a positive leaf, and then every odd leaf must equal one, contradicting s equal to five. The grid point with leaves three and both heavier coordinates five attains one.

**Theorem 1.2 (The all-radius two-unit bound is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowSharpness.refutes_two_unit_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proposed bound quantifies over all natural distances and radii and over nonempty inclusion covers of at most five feasible positive sets. Its application to the radius-five rectangle would bound ten thirds minus one by two.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowSharpness.rectangle_loss_attained`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowSharpness.refutes_two_unit_bound`
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding](FiveRowSharpRounding.md)
