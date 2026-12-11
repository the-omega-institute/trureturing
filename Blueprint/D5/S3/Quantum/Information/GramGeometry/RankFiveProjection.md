# Sharp rank-five projection probability

## Abstract

The greatest rank-five projection probability for real five-by-five flat product states is nineteen twenty-fifths.

**Theorem 1.1 (The attained maximum).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RankFiveProjection.sharp_normalized_flat_five_by_five_projection`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RankFiveProjection.sharp_normalized_flat_five_by_five_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B be a real positive semidefinite operator of trace one on real five-by-five tensors. Its quadratic form on each real product is the product of squared norms divided by 25. Over all such B and all rank-five orthogonal projectors P, the attained maximum of the trace of PB is 19/25.

Apply the sharp leading-five bound to 25B. In an eigenbasis, the diagonal entries of P lie in the unit interval and sum to five. The projection onto five leading eigenvectors of the octonion example attains the bound.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RankFiveProjection.sharp_normalized_flat_five_by_five_projection`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity](FiveByFiveFlatProductPurity.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveExactPrefix](RealFiveByFiveExactPrefix.md)
