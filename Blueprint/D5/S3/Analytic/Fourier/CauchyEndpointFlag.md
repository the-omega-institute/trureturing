# The Cauchy endpoint flag direction

## Abstract

The normalized endpoint flag direction for the fixed-rank Cauchy cut.

**Theorem 1.1 (The normalized flag vector with positive endpoint coefficient).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyEndpointFlag.endpointFlagVector_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyEndpointFlag.endpointFlagVector_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* NIST Digital Library of Mathematical Functions (2010). *DLMF Chapter 18, classical Jacobi polynomials*. URL: <https://dlmf.nist.gov/18>.

*Commentary.*

In dimension ell+n+1, take sqrt(2n+1) times q^n times the shifted Jacobi polynomial of degree ell with parameter 2n+1. This polynomial belongs to the order-n flag and is perpendicular to every polynomial in the next flag for the ambient unweighted integral on [0,1]. Its squared norm is one and its order-n coefficient is sqrt(2n+1) times choose(ell+2n+1,ell). Repeated integration by parts gives weighted orthogonality from cleared Rodrigues. Integrating the derivative of q^(2n+1) times the squared Jacobi polynomial gives the ambient norm, using the value at one and orthogonality against the polynomial derivative. [Reviewed Books proof, equation (8)](https://github.com/the-omega-institute/trureturing-books/issues/10415#issuecomment-7689263029).

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyEndpointFlag.endpointFlagVector_spec`
- Dependency: [D5/S3/Analytic/ShiftedJacobi](../ShiftedJacobi.md)
