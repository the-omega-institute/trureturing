# Gaussian alternating bilinear quotient

## Abstract

Gaussian alternating bilinear quotient

**Definition 1.1 (Coordinate assembly).**

Lean statement: `D5/S3/Topology/Measures/GaussianAlternatingQuotient.assemble`

*Formalization.* `D5/S3/Topology/Measures/GaussianAlternatingQuotient.assemble` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite input-coordinate type I, sample index type R, real inner product space V and orthonormal basis b indexed by I, assemble b z r sums z(r,i) times b i over I for z in the real Euclidean space indexed by R × I and r in R.

**Definition 1.2 (Ordered energy quotient).**

Lean statement: `D5/S3/Topology/Measures/GaussianAlternatingQuotient.quotient`

*Formalization.* `D5/S3/Topology/Measures/GaussianAlternatingQuotient.quotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real bilinear map T from V × V to a real inner product space W, quotient b T z sums the squared norms of the images of all ordered pairs of assembled vectors, divided by the square of their total squared norm. At zero the quotient is zero by real division.

**Theorem 1.3 (The Gaussian alternating bilinear expectation).**

Lean statement: `D5/S3/Topology/Measures/GaussianAlternatingQuotient.expectation`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/GaussianAlternatingQuotient.expectation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonempty finite R and I, an orthonormal basis b of V indexed by I, any real bilinear T with T(x,x)=0 for every x, and any positive real sigma, the integral of quotient b T (sigma times z) under the standard Gaussian of the product coordinate space is m(m−1)C/[md(md+2)]. Here m=card R, d=card I and C is the sum of squared norms of T(b i,b j) over all ordered basis pairs. Parseval gives the exact denominator and cancellation of the common scale. The fourth-moment identity leaves one pairing for different sample blocks. Equal sample indices contribute zero.

## References

- Truth anchor: `D5/S3/Topology/Measures/GaussianAlternatingQuotient.assemble`
- Truth anchor: `D5/S3/Topology/Measures/GaussianAlternatingQuotient.expectation`
- Truth anchor: `D5/S3/Topology/Measures/GaussianAlternatingQuotient.quotient`
- Dependency: [D5/S3/Topology/Measures/NormalizedGaussianFourthMoment](NormalizedGaussianFourthMoment.md)
