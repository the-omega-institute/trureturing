# Gravgaard and Lee’s Conjecture 2.8

## Abstract

A bounded continued fraction and a point in the unit-interval complement of the bounded-digit union cannot sum to an integer.

**Definition 1.1 (Regular continued fractions with digits at most k).**

Lean statement: `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.boundedDigitClass`

*Formalization.* `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.boundedDigitClass` (`✓ std3`).

*Citation.* Maiken Gravgaard and Ying Wai Lee (2026). *Decomposition of real numbers into sums of Lüroth sets*. URL: <https://arxiv.org/html/2506.12513v2#S2.Thmtheorem8>.

*Commentary.*

Section 1.1 defines F≤k using infinite regular continued fractions [a₁,a₂,…] with 1 ≤ aᵢ ≤ k. For x in (0,1), the Lean definition requires every position of (GenContFract.of x).s to contain a pair with numerator one and an integer partial denominator in that range. Stream index n reads the (n+1)st digit. The limit equivalence identifies membership at each k with being the limit of the finite nested reciprocals of one infinite sequence of natural digits in [1,k]. The length-zero truncation is 0. A bound of zero gives an empty class.

**Definition 1.2 (The union of bounded-digit classes).**

Lean statement: `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.B`

*Formalization.* `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.B` (`✓ std3`).

*Citation.* Maiken Gravgaard and Ying Wai Lee (2026). *Decomposition of real numbers into sums of Lüroth sets*. URL: <https://arxiv.org/html/2506.12513v2#S2.Thmtheorem8>.

*Commentary.*

B is the union of the stream digit classes over all natural digit bounds k. The equivalence at each k identifies B with the union of the paper’s nested-fraction limit sets.

**Definition 1.3 (Coverage by integer translates).**

Lean statement: `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.claim`

*Formalization.* `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.claim` (`✓ std3`).

*Citation.* Maiken Gravgaard and Ying Wai Lee (2026). *Decomposition of real numbers into sums of Lüroth sets*. URL: <https://arxiv.org/html/2506.12513v2#S2.Thmtheorem8>.

*Commentary.*

Section 2.1 uses the union of the nested-fraction limit sets from Section 1.1. For every real r, the claim asks for x in that union, y in its complement in [0,1], and an integer m with x + y = r + m. The complement includes both endpoints and every rational in [0,1].

**Theorem 1.4 (The mixed sumset omits zero modulo one).**

Lean statement: `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.result`

*Proof.* Machine-checked in Lean as `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.result` (`✓ std3`). ∎

*Resolves.* `Problems/gravgaard-lee-2026-conjecture-2-8` (refuted) by `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gravgaard-lee-2026-conjecture-2-8","declaration_gid":"D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Maiken Gravgaard and Ying Wai Lee (2026). *Decomposition of real numbers into sums of Lüroth sets*. URL: <https://arxiv.org/html/2506.12513v2#S2.Thmtheorem8>.

*Commentary.*

The Gauss map sends x to the fractional part of 1/x and drops the first regular continued-fraction digit. Removing or restoring that first digit preserves membership in B for x in (0,1). For 0 < x < 1/2, one Gauss step from x and two from 1 − x reach the same tail. Applying the same identity to 1 − x treats x > 1/2. The stream at 1/2 terminates. It follows that x ∈ B if and only if 1 − x ∈ B.

The proof identifies the limit union with B and converts integer-translate coverage into equivalent fractional-part coverage for the mixed sumset formed from B and its complement in [0,1]. Every such sum lies strictly between zero and two. An integer sum must therefore equal one, forcing the second summand to be 1 − x, which belongs to B. The fractional-part image omits zero, which refutes the claim at r = 0.

## References

- Truth anchor: `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.B`
- Truth anchor: `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.boundedDigitClass`
- Truth anchor: `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.claim`
- Truth anchor: `D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.result`
