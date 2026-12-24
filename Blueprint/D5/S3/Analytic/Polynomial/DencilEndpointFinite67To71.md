# Dencil's endpoint minimum from degree 67 through 71

## Abstract

Dencil's endpoint comparison for odd degrees 67 through 71.

**Theorem 1.1 (Odd degrees from 67 through 71).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. A. D. Miuran Dencil (2026). *Boundary modulus monotonicity and sharp parameter classification for terminating hypergeometric polynomials*. DOI: [10.48550/arXiv.2612.04540](https://doi.org/10.48550/arXiv.2612.04540). URL: <https://arxiv.org/abs/2612.04540v1>.

*Commentary.*

For every odd natural number n with 67 ≤ n ≤ 71, every real α with 1 < α ≤ 2, and every real x with −1 ≤ x ≤ 1, Dencil's sign polynomial satisfies Q(α,n)(−1) ≤ Q(α,n)(x). This is the finite degree range from Conjecture 24.1 in arXiv:2612.04540v1, §24, p. 42.

The analytic threshold theorem gives the inequality for every odd n ≥ 67. Writing t = α−1 and x = −cos u, the proof separates the oscillatory estimate at (n+t)u = 3 and bounds the smooth error on the unit disk using the reciprocal moduli of the two complex phase factors. On x ≥ 3/4 it uses the finite Chebyshev partial-sum bound.

The earlier independent certificates for 67, 69, and 71 remain available in the degree-specific modules. They certify 133, 137, and 141 parameter rows, respectively.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71`
- Dependency: [D5/S3/Analytic/Polynomial/DencilThreshold77](DencilThreshold77.md)
