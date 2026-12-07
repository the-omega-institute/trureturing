# Dencil's endpoint minimum at degree 67

## Abstract

Dencil's endpoint comparison at degree 67.

**Theorem 1.1 (The degree-67 endpoint minimum).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilEndpointFinite67.endpoint_minimum_degree_67`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilEndpointFinite67.endpoint_minimum_degree_67` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. A. D. Miuran Dencil (2026). *Boundary modulus monotonicity and sharp parameter classification for terminating hypergeometric polynomials*. DOI: [10.48550/arXiv.2612.04540](https://doi.org/10.48550/arXiv.2612.04540). URL: <https://arxiv.org/abs/2612.04540v1>.

*Commentary.*

For every real α with 1 < α ≤ 2 and every real x with −1 ≤ x ≤ 1, Dencil's sign polynomial satisfies Q(α,67)(−1) ≤ Q(α,67)(x). This is the degree-67 case of Conjecture 24.1 in arXiv:2612.04540v1, §24, p. 42.

The packed replay checks the signed integer convolution and the coefficient tables. Four batches verify all 133 parameter rows, indexed 0 through 132, using scaled Bernstein coefficients and the shortened midpoint recurrence with subdivision depth at most eight. Endpoint certificate soundness gives the comparison on the full real intervals, including α = 2 and both comparison endpoints.

The companion range reduction uses this degree-67 result directly and requires the fuel-eight checker result at either remaining odd degree, 69 or 71. Those two checker results complete the original odd-degree comparison on 67 ≤ n ≤ 71.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointFinite67.endpoint_minimum_degree_67`
