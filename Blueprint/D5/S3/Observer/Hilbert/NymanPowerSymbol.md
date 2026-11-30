# Sharp half-line bound for power-supported Nyman synthesis

## Abstract

The minimum of the fractional-part autocorrelation symbol gives the exact half-line synthesis bound on powers of a fixed integer base.

Fix an integer base p at least two. Let A(lambda) be the integral of the product of the fractional parts of t and lambda*t against dt/t^2 on the positive half-line. The lag-k coefficient is p^(k/2) A(p^(-k)). The real Fourier symbol is the lag-zero coefficient plus twice the cosine series of the positive lags.

**Theorem 1.1 (The symbol minimum is the greatest uniform lower bound).**

Lean statement: `D5/S3/Observer/Hilbert/NymanPowerSymbol.power_synthesis_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanPowerSymbol.power_synthesis_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte, Michel Balazard, Bernard Landreau, and Éric Saias (2005). *Étude de l’autocorrélation multiplicative de la fonction « partie fractionnaire »*. DOI: [10.1007/s11139-005-0834-4](https://doi.org/10.1007/s11139-005-0834-4). URL: <https://arxiv.org/html/math/0306251v1#S8>.

*Acknowledgement.* Robert M. Gray (2006). *Toeplitz and Circulant Matrices: A Review*. DOI: [10.1561/0100000006](https://doi.org/10.1561/0100000006). URL: <https://ee.stanford.edu/~gray/toeplitz.pdf>.

*Commentary.*

The cosine series converges absolutely and uniformly. The symbol attains its minimum on the closed interval from zero to twice pi. Its minimum is the greatest real constant C such that for every finite cutoff and all complex coefficients supported on powers of p, the squared L2 norm of the actual synthesis is at least C times the sum of squared coefficient moduli with weights 1/n.

After changing to reciprocal coordinates and rescaling, the Gram entries depend only on the difference of the two exponents. Splitting the autocorrelation integral at one and at the reciprocal dilation bounds the coefficients by a summable geometric sequence with a linear factor.

Integrating the symbol times the squared modulus of a finite trigonometric polynomial gives that vector's Gram energy. For the reverse bound, finite phase vectors on consecutive exponents give normalized energies with lag weights max(0, 1-k/N). These energies converge to the symbol at the chosen phase, including at a minimizer. Rescaling the coefficients at the arithmetic indices gives the identical quotient for the original synthesis.

The result applies separately to each integer base, including composite bases. It characterizes the optimum without identifying a minimizing phase or its numerical value.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanPowerSymbol.power_synthesis_sharp`
- Dependency: [D5/S3/Observer/Hilbert/NymanBeurlingFiniteGramDistance](NymanBeurlingFiniteGramDistance.md)
