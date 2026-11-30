# A signed remainder for the Nyman autocorrelation

## Abstract

The signed remainder at a reciprocal integer is cubic in its reciprocal.

**Theorem 1.1 (A signed cubic remainder at reciprocal integers).**

Lean statement: `D5/S3/Observer/Hilbert/NymanAutocorrelationCorrection.autocorrelation_integer_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanAutocorrelationCorrection.autocorrelation_integer_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte, Michel Balazard, Bernard Landreau, and Éric Saias (2005). *Étude de l’autocorrélation multiplicative de la fonction « partie fractionnaire »*. DOI: [10.1007/s11139-005-0834-4](https://doi.org/10.1007/s11139-005-0834-4). URL: <https://arxiv.org/html/math/0306251v1#S8>.

*Commentary.*

For an integer q at least one, put C(q) equal to half the sum of 1 minus Euler's constant, log(2 pi), and log(q). Subtract q A(1/q) minus C(q) from pi squared divided by 72q. The resulting deficit lies between zero and 1/(24 q^3), inclusive.

Integration by parts on each fine cell pairs the centered sawtooth with the weight increment and a signed integral against its third derivative. The polynomial weight vanishes at both endpoints and is bounded by 1/16. Summing the increments on each unit interval and then taking the infinite limit gives the centered tail's leading term from the inverse-square series.

The first summand of the convergent Stirling difference series gives the lower step bound. Telescoping its deficit from the upper Stirling step gives the required cubic error for the front integral.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanAutocorrelationCorrection.autocorrelation_integer_correction`
- Dependency: [D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure](NymanAutocorrelationEnclosure.md)
