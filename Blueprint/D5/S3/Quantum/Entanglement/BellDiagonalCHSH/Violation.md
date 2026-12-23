# Strict spin CHSH violation on concurrence slices

## Abstract

Strict spin CHSH violation on concurrence slices.

**Theorem 1.1 (The saturation plateau).**

$$cstar\le c<1\implies P(c)=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_saturated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The critical concurrence c* is (3/√2−1)/2. At c = c*, each corner has one nonviolating state, its centroid, which has zero slice area. For c* < c < 1 the nonviolating set is empty in each corner.

**Theorem 1.2 (The unique threshold state).**

$$sublevel(cstar,1)=\{centroid(cstar)\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.threshold_sublevel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the reference Φ⁺ corner, each pair sum is bounded by twice the centroid coordinate. Since the three pair sums add to a fixed value, equality forces all three coordinates to agree.

**Theorem 1.3 (Equality at the centroid).**

$$score(centroid(cstar))=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.threshold_centroid_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The centroid in the reference Φ⁺ corner at c = c* has spectral score exactly one.

**Theorem 1.4 (Strict pointwise increase on the coupled simplex).**

$$0<c<d<1,p\in slice(0)\implies score(c,simplexChart(c,p))<score(d,simplexChart(d,p))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.simplex_score_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The chart transports the same point of the reference slice at zero to the two concurrence slices in the Φ⁺ corner. At least one coordinate of each pair increases, and nonnegativity gives strict increase of the squared pair sum. At the untransported point (1/2, 1/2) the scores at c = 1/16 and d = 1/8 both equal the square root of 1/2.

**Theorem 1.5 (Strict increase of the area fraction).**

$$0<c<d\le cstar\implies P(c)<P(d)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_strictMono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An interior point on the path from centroid to vertex crosses at an intermediate concurrence. Its open neighborhood has positive area and different outcomes at the two given concurrences.

**Theorem 1.6 (Exact fraction at concurrence one half).**

$$P(1/2)=21/5-24arctan(1/7)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At concurrence one half the circular cutoff is one. Substituting the explicit crossing into the cumulative distribution and taking a complementary angle gives the arctangent expression.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.simplex_score_strict`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.threshold_centroid_score`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.threshold_sublevel`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_half`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_saturated`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_strictMono`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution](Distribution.md)
