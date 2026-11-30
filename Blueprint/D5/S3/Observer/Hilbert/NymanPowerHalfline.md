# Half-line lower bound for power-supported Nyman synthesis

## Abstract

The finite Nyman synthesis on the positive half-line controls the coefficient energy with weights 1/n on powers of any integer base.

Let p be an integer at least two and N a natural cutoff. Take complex coefficients c_n for 1 <= n <= N that vanish outside powers of p. The exponent zero includes the index one. T is the actual finite synthesis taking c to the function that sums c_n times the fractional part of 1/(nx) for x>0, with Lebesgue measure on the positive real half-line.

**Theorem 1.1 (Uniform lower bound).**

$$\frac{1}{182} \sum_{n=1}^{N} \frac{\lvert c_{n}\rvert^{2}}{n} \le \lvert\lvert Tc\rvert\rvert^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanPowerHalfline.power_synthesis_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte, Michel Balazard, Bernard Landreau, and Éric Saias (2005). *Étude de l’autocorrélation multiplicative de la fonction « partie fractionnaire »*. DOI: [10.1007/s11139-005-0834-4](https://doi.org/10.1007/s11139-005-0834-4). URL: <https://arxiv.org/html/math/0306251v1#S8>.

*Commentary.*

Put t=1/x and b_a=c_(p^a)/p^a. The squared norm equals the integral of the squared modulus of the synthesis in reciprocal coordinates with density 1/t^2. At scale q=floor(p/2)*p^a, the difference between t and t+q for q/2<t<q cancels the terms up to exponent a. The terms above a are linear on this pair of windows, so the difference reads q times their coefficient tail in the b coordinates.

The two window families are separately disjoint. Integrating their pointwise difference bound controls the weighted tails simultaneously. The cell 0<t<1 supplies the initial tail, and differences of consecutive tails recover b. This gives the asserted coefficient weight with a constant uniform in p and N. The result also covers composite bases, the empty cutoff and the zero vector. The argument gives 1/182 and leaves sharpness for the half-line synthesis undetermined.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanPowerHalfline.power_synthesis_lower`
- Dependency: [D5/S3/Observer/Hilbert/NymanGramLower](NymanGramLower.md)
