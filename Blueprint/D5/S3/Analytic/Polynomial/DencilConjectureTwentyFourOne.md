# Dencil Conjecture 24.1

## Abstract

The odd-degree endpoint minimum of Dencil's sign polynomial.

**Theorem 1.1 (The endpoint minimum for all odd degrees).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1` (`✓ std3`). ∎

*Resolves.* `Problems/dencil-2026-odd-degree-endpoint-minimum` (proved) by `D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dencil-2026-odd-degree-endpoint-minimum","declaration_gid":"D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* J. A. D. Miuran Dencil (2026). *Boundary modulus monotonicity and sharp parameter classification for terminating hypergeometric polynomials*. DOI: [10.48550/arXiv.2612.04540](https://doi.org/10.48550/arXiv.2612.04540). URL: <https://arxiv.org/abs/2612.04540v1>.

*Commentary.*

For every odd natural number n ≥ 3 and every real α with 1 < α ≤ 2, the second-kind Chebyshev sign polynomial satisfies Q(α,n)(−1) ≤ Q(α,n)(x) for every real x with −1 ≤ x ≤ 1. This is Conjecture 24.1 in arXiv:2612.04540v1, §24, p. 42. Section 5 introduces the sign polynomial using the finite coefficient correlations.

The finite range through degree 23 and the analytic theorem for odd degrees at least 77 leave precisely the 26 odd degrees from 25 to 75. The degree-25 endpoint theorem handles n = 25 with one batch and 49 parameter rows. The residual checker handles the 20 odd degrees from 27 through 65 and verifies 1,820 rows. The proof then applies odd_endpoint_minimum_67_to_75 for the five odd degrees from 67 to 75, whose prerequisite certificates verify 705 rows. The three parts contain 49 + 1,820 + 705 = 2,574 rows in total. For each degree, the integer checker verifies the 2n−1 parameter rows of the cleared polynomial margin, with dyadic subdivision depth at most eight. Signed integer radix identities and coefficient bounds verify the convolution rows. A shared Bernstein transform and contiguous row batches recover the original checker. For the largest degrees, four batches share the same verified tables and compute each subdivision from the edges of a shrinking triangle. Checker soundness supplies the endpoint comparison on the full real intervals.

The odd-degree partition is exhaustive. The certificate soundness and the two boundary theorems include α = 2 and both comparison endpoints.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1`
- Dependency: [D5/S3/Analytic/Polynomial/DencilEndpointFinite23](DencilEndpointFinite23.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilEndpointFinite25](DencilEndpointFinite25.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75](DencilEndpointFinite67To75.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilThreshold77](DencilThreshold77.md)
