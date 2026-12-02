# Integer-dilation fractional-part autocorrelation

## Abstract

The autocorrelation at a reciprocal integer has a logarithmic main term and an explicit one-sided error.

**Theorem 1.1 (An enclosure at a reciprocal integer).**

Lean statement: `D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure.autocorrelation_integer_enclosure`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure.autocorrelation_integer_enclosure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte, Michel Balazard, Bernard Landreau, and Éric Saias (2005). *Étude de l’autocorrélation multiplicative de la fonction « partie fractionnaire »*. DOI: [10.1007/s11139-005-0834-4](https://doi.org/10.1007/s11139-005-0834-4). URL: <https://arxiv.org/html/math/0306251v1#S8>.

*Commentary.*

For every integer q at least one, set C(q) to half of 1 minus Euler's constant plus log(2 pi) plus log(q). Then q times the autocorrelation A(1/q) lies between C(q) and C(q) plus 5/(24 q).

Below q, the fractional part of t/q equals t/q except at the upper endpoint. The integral of the fractional part of t divided by t is q minus q log(q) plus log(q!). Stirling's inequalities put the error of this contribution between zero and 1/(12 q).

Above q, rescale t by q. On each unit interval the weight given by the fractional part of the rescaled variable divided by its square is increasing up to the next jump. The centered sawtooth has zero mean on cells of length 1/q. Its weighted integral on a cell is nonnegative and at most the increase of the weight divided by 8 q. Sum the weight increments before taking the infinite limit to obtain a tail error from zero to 1/(8 q). The mean contribution is half of 1 minus Euler's constant.

Substitution of q equal to a power of p bounds each coefficient in the symbol of the power-supported Nyman synthesis. Evaluation of a particular optimal constant also uses a bound on the omitted terms.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure.autocorrelation_integer_enclosure`
- Dependency: [D5/S3/Arith/FactorialRatio/GridAntidiagonalTrafficBound](../../Arith/FactorialRatio/GridAntidiagonalTrafficBound.md)
- Dependency: [D5/S3/Constants/InnerProducts/FractionalReciprocalInnerProduct](../../Constants/InnerProducts/FractionalReciprocalInnerProduct.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanPowerPhase](NymanPowerPhase.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanPowerSymbol](NymanPowerSymbol.md)
