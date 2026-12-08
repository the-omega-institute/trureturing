# Dencil's endpoint minimum at degree 69

## Abstract

Dencil's endpoint comparison at degree 69.

**Theorem 1.1 (The degree-69 endpoint minimum).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilEndpointFinite69.endpoint_minimum_degree_69`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilEndpointFinite69.endpoint_minimum_degree_69` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. A. D. Miuran Dencil (2026). *Boundary modulus monotonicity and sharp parameter classification for terminating hypergeometric polynomials*. DOI: [10.48550/arXiv.2612.04540](https://doi.org/10.48550/arXiv.2612.04540). URL: <https://arxiv.org/abs/2612.04540v1>.

*Commentary.*

For every real α with 1 < α ≤ 2 and every real x with −1 ≤ x ≤ 1, Dencil's sign polynomial satisfies Q(α,69)(−1) ≤ Q(α,69)(x). This is the degree-69 case of Conjecture 24.1 in arXiv:2612.04540v1, §24, p. 42.

The packed replay checks the signed integer convolution and the coefficient tables. Four batches verify all 137 parameter rows, indexed 0 through 136, using scaled Bernstein coefficients and the shortened midpoint recurrence with subdivision depth at most eight. Endpoint certificate soundness gives the comparison on the full real intervals, including α = 2 and both comparison endpoints.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointFinite69.endpoint_minimum_degree_69`
