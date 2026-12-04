# Three-probe positivity of five-band autocorrelations

## Abstract

The exact coefficient region for three-probe positivity of a five-band autocorrelation.

**Theorem 1.1 (Three coefficient inequalities for all real triples).**

Lean statement: `D5/S3/Analytic/MomentMinors/FiveBandTriplePositivity.three_probes_posSemidef_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/FiveBandTriplePositivity.three_probes_posSemidef_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a positive band period L and a nonzero square-integrable generator essentially supported on an interval shorter than L. Use central coefficient one, complex coefficients a and b at offsets one and two, and their conjugates at the negative offsets. Every three-probe matrix is positive semidefinite exactly when |b − a²| ≤ 1 − |a|², 2|b|² ≤ 1, and |a|² + |b|² ≤ 1.

The bounded-gap characterization reduces the test to two gaps of lengths one, two or three. At the unit middle pivot, the Schur complement has diagonal entries 1 − |x|² and 1 − |y|² and upper entry z − xy, where x and y are the adjacent coefficients and z is the outer one. Mathlib's Matrix.PosDef.fromBlocks₁₁ gives the block reduction. A two-by-two Hermitian matrix with real diagonal entries is positive semidefinite precisely when the diagonal entries and determinant are nonnegative. The proof includes singular diagonal entries.

The gap pairs (1,1), (2,2) and (1,2) yield the three constraints. Reversing the mixed pair gives the same condition. A gap of length three has zero crossing entries, so positivity reduces to the modulus bound on the remaining coefficient. The three constraints characterize a fixed probe order. A stationary determinantal point-process construction has additional spectral occupation and local trace-class conditions.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/FiveBandTriplePositivity.three_probes_posSemidef_iff`
- Dependency: [D5/S3/Analytic/MomentMinors/MultibandProbePositivity](MultibandProbePositivity.md)
