# Dencil's endpoint minimum at degree 73

## Abstract

Dencil's endpoint comparison at degree 73.

**Theorem 1.1 (The degree-73 endpoint minimum).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilEndpointFinite73.endpoint_minimum_degree_73`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilEndpointFinite73.endpoint_minimum_degree_73` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. A. D. Miuran Dencil (2026). *Boundary modulus monotonicity and sharp parameter classification for terminating hypergeometric polynomials*. DOI: [10.48550/arXiv.2612.04540](https://doi.org/10.48550/arXiv.2612.04540). URL: <https://arxiv.org/abs/2612.04540v1>.

*Commentary.*

For every real α with 1 < α ≤ 2 and every real x with −1 ≤ x ≤ 1, Dencil's sign polynomial satisfies Q(α,73)(−1) ≤ Q(α,73)(x). This is the degree-73 case of Conjecture 24.1 in arXiv:2612.04540v1, §24, p. 42.

The packed replay checks the signed integer convolution and the coefficient tables. Four batches verify all 145 parameter rows, indexed 0 through 144, using scaled Bernstein coefficients and midpoint subdivision of depth at most eight. For 1 < α < 2, the substitution t = (α − 1)/(2 − α) gives t > 0. The bounds −1 ≤ x ≤ 1 put y = (x + 1)/2 in [0,1], where Bernstein soundness makes each row nonnegative. At α = 2, the constant-polynomial boundary theorem gives equality for every real x.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointFinite73.endpoint_minimum_degree_73`
