# Minimizing phase of power-supported Nyman synthesis

## Abstract

For integer bases at least 289, the power-supported Nyman synthesis symbol has its unique minimum on the closed interval from zero to twice pi at pi.

**Theorem 1.1 (The symbol at pi gives the sharp constant).**

Lean statement: `D5/S3/Observer/Hilbert/NymanPowerPhase.power_synthesis_sharp_at_pi`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanPowerPhase.power_synthesis_sharp_at_pi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte, Michel Balazard, Bernard Landreau, and Éric Saias (2005). *Étude de l’autocorrélation multiplicative de la fonction « partie fractionnaire »*. DOI: [10.1007/s11139-005-0834-4](https://doi.org/10.1007/s11139-005-0834-4). URL: <https://arxiv.org/html/math/0306251v1#S8>.

*Commentary.*

For every integer base p at least 289, S_p(pi) is strictly smaller than S_p(theta) for every other theta from zero to twice pi. It is the greatest real m for which m times the weighted coefficient energy is at most the squared L2 norm of the actual positive-half-line synthesis. This applies to every finite cutoff and every complex coefficient vector supported on powers of p. The coefficient at index n has weight 1/n, and exponent zero allows index one.

Write theta as pi plus x. The odd harmonics contribute nonnegatively to half the symbol difference, and the first harmonic contributes b_p(1) times 1 minus cos(x). The inequality 1 minus cos(k x) at most k squared times 1 minus cos(x) bounds the losses at the even harmonics.

The autocorrelation at 1/p contributes 1/p from the interval from zero to one. In the interior of each unit interval from n to n+1 below p, the fractional part of t/p is t/p and the reciprocal of t is at least 1/(n+1). Summing the resulting harmonic bound gives b_p(1) at least (1+log p)/(2 sqrt(p)). The geometric bound for the squared-frequency-weighted even coefficients is 8(1+log p)/(p-8). The first bound strictly exceeds the second throughout the stated range.

The sharp-constant characterization transfers the strict symbol minimum to the actual synthesis. The estimate supplies a sufficient threshold. Bases below 289 and numerical enclosures for the optimum remain outside this result.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanPowerPhase.power_synthesis_sharp_at_pi`
- Dependency: [D5/S3/Observer/Hilbert/NymanPowerSymbol](NymanPowerSymbol.md)
