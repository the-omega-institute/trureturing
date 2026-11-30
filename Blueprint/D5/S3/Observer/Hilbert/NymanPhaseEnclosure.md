# An enclosure at the alternating Nyman phase

## Abstract

The alternating phase of the power symbol lies in an explicit asymmetric interval.

**Theorem 1.1 (An explicit enclosure for the symbol at pi).**

Lean statement: `D5/S3/Observer/Hilbert/NymanPhaseEnclosure.symbol_pi_closed_enclosure`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanPhaseEnclosure.symbol_pi_closed_enclosure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte, Michel Balazard, Bernard Landreau, and Éric Saias (2005). *Étude de l’autocorrélation multiplicative de la fonction « partie fractionnaire »*. DOI: [10.1007/s11139-005-0834-4](https://doi.org/10.1007/s11139-005-0834-4). URL: <https://arxiv.org/html/math/0306251v1#S8>.

*Commentary.*

For every integer p at least two set r to the reciprocal of sqrt(p), and B to log(2 pi) minus Euler's constant. The central expression M is (B - r)/(1 + r) minus r log(p)/(1 + r)^2. The value of the power-supported Nyman symbol at pi lies between M minus 5 r^3/(12(1 - r^6)) and M plus 5 r^6/(12(1 - r^6)).

Write the diagonal autocorrelation as the integral of the squared fractional part divided by t squared. On an open unit cell starting at j, subtract this integrand from twice the fractional part divided by t. The difference is 1 minus j squared divided by t squared, whose cell integral is 1/(j + 1). Summation gives a harmonic number, and the factorial integral, Stirling limit and harmonic limit give the diagonal value B.

For k at least one, apply the reciprocal-integer enclosure at p^k. Twice the lag-k coefficient is r^k times (1 + B + k log(p)), with a nonnegative error at most (5/12) r^(3k). At pi the cosine sends each lag to its parity sign. Geometric and first-moment sums give M. Omitting the even residuals bounds the total from below, and omitting the odd residuals bounds it from above.

For integer bases at least 289, the unique-minimum theorem identifies this same symbol value as the sharp synthesis constant. The enclosure holds at pi for every integer base at least two.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanPhaseEnclosure.symbol_pi_closed_enclosure`
- Dependency: [D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure](NymanAutocorrelationEnclosure.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanPowerPhase](NymanPowerPhase.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanPowerSymbol](NymanPowerSymbol.md)
