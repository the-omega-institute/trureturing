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

The three complete certificate families use four contiguous fuel-eight batches for each degree. Their ranges contain 133, 137, and 141 rows, for 411 parameter rows in total. The shared packed support checks the signed radix identities, dense coefficient tables, Bernstein transforms, and midpoint subdivisions in the kernel.

The proof uses the standalone endpoint minimum theorems for degrees 67 and 69. For degree 71, endpoint certificate soundness transports the checked certificate to the full real parameter and comparison intervals.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71`
- Dependency: [D5/S3/Analytic/Polynomial/DencilEndpointFinite67](DencilEndpointFinite67.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilEndpointFinite69](DencilEndpointFinite69.md)
