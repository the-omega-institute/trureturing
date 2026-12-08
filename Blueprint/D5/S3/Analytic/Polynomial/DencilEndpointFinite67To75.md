# Dencil's endpoint minimum from degree 67 through 75

## Abstract

Dencil's endpoint comparison for odd degrees 67 through 75.

**Theorem 1.1 (Odd degrees from 67 through 75).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. A. D. Miuran Dencil (2026). *Boundary modulus monotonicity and sharp parameter classification for terminating hypergeometric polynomials*. DOI: [10.48550/arXiv.2612.04540](https://doi.org/10.48550/arXiv.2612.04540). URL: <https://arxiv.org/abs/2612.04540v1>.

*Commentary.*

For every odd natural number n with 67 ≤ n ≤ 75, every real α with 1 < α ≤ 2, and every real x with −1 ≤ x ≤ 1, Dencil's sign polynomial satisfies Q(α,n)(−1) ≤ Q(α,n)(x). This is the finite degree range from Conjecture 24.1 in arXiv:2612.04540v1, §24, p. 42.

For degrees 67, 69, and 71, the proof applies odd_endpoint_minimum_67_to_71, which uses 133, 137, and 141 certificate rows, respectively. For degree 73, the proof applies endpoint_minimum_degree_73, which uses 145 rows. The degree-75 checker contributes 149 rows, giving 705 parameter rows in total. Each degree uses four contiguous fuel-eight batches. The shared packed support checks the signed radix identities, dense coefficient tables, Bernstein transforms, and midpoint subdivisions in the kernel.

For degree 75, endpoint certificate soundness transports degree_75_checked to the full real parameter and comparison intervals.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75`
- Dependency: [D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71](DencilEndpointFinite67To71.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilEndpointFinite73](DencilEndpointFinite73.md)
