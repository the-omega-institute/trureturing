# The cubic mass of two ordered gaps

## Abstract

The cubic mass of two ordered gaps

**Theorem 1.1 (Evaluate the two-gap cubic mass).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass.cubicGapMass_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass.cubicGapMass_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ p < q, partial fractions express the residual kernel as the difference of two scaled Cauchy tails divided by q²−p². Integrating gives K(p,q) = 2(q⁵−p⁵)/(q²−p²). The open ordering keeps the denominator nonzero and allows p = 0.

**Theorem 1.2 (A lower bound uniform in the gap ratio).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass.two_le_cubicGapMass_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass.two_le_cubicGapMass_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two-gap formula gives K(p,q) ≥ 2q³, since q³p² ≥ p⁵. This lower bound controls division by the cubic mass as both gaps shrink and the ratio approaches either endpoint or varies without converging.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass.cubicGapMass_pair`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass.two_le_cubicGapMass_pair`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect](NymanCubicGapDefect.md)
