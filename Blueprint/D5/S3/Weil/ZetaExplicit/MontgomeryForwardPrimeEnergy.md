# Mean square of the positive log-prime term

## Abstract

The forward prime series has a uniform mean-square upper bound.

**Theorem 1.1 (Uniform bound for the forward prime term).**

Lean statement: `D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy.positive_prime_mean_square`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy.positive_prime_mean_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

Let x ≥ 1 and T ≥ 2. The integral from 0 to T of the squared modulus of the positive log-prime series is at most 288π(log 4 + 4)(T + x)log(2x). The coefficient of exp(−it log n) is Λ(n) min(n/x, x/n)/√n for n ≥ 1.

The finite Dirichlet estimate weights each squared coefficient by T + n. Chebyshev's cumulative bound for the von Mangoldt weight and its pointwise logarithmic bound control those coefficients. The part n ≤ x contributes at most (log 4 + 4)x log(2x) to the enlarged squared coefficient mass. The dyadic shell with lower edge 2^k x has the same bound times 2(k + 1)2^(−k). Their sum bounds the two coefficient moments used in the length weight.

The exact Montgomery formula supplies absolute convergence of the coefficient series. The sum of their norms dominates all partial Dirichlet polynomials on the finite integration interval. Dominated convergence passes the uniform estimate to the forward prime series.

The other prime term, the pole evaluations and the Gamma integral enter the full energy. The uniform upper bound here covers the forward term. Equation (2.19) in Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh estimates the complete energy asymptotically.

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy.positive_prime_mean_square`
- Dependency: [D5/S3/Analytic/Asymptotics/DirichletLengthMeanSquare](../../Analytic/Asymptotics/DirichletLengthMeanSquare.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula](MontgomeryFullFormula.md)
