# Axial projection of Euclidean surface measure

## Abstract

The axial marginal of the normalized Euclidean surface measure in dimension three.

**Theorem 1.1 (Axial projection gives constant interval density).**

Lean statement: `D5/S3/Analysis/SphereAxialLaw.axialLaw_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/SphereAxialLaw.axialLaw_eq` (`✓ std3`). ∎

*Citation.* George Marsaglia (1972). *Choosing a Point from the Surface of a Sphere*. DOI: [10.1214/aoms/1177692644](https://doi.org/10.1214/aoms/1177692644). URL: <https://projecteuclid.org/euclid.aoms/1177692644>.

*Commentary.*

Use the real Euclidean three-space given by the two-norm product of the real line and the complex plane. Normalize the unit sphere's Euclidean surface measure by dividing by four pi. For any nonzero spatial vector q, the inner product with q pushes this probability law to Lebesgue measure on the open interval from minus the norm of q to its norm, with density one divided by twice that norm. The endpoints have zero measure.

Integrate the test of the normalized axial coordinate over the unit ball. Polar coordinates in the perpendicular plane and two one-dimensional substitutions give a constant multiple of the interval integral. The spherical disintegration of the same ball integral identifies the surface measure. An orthogonal reflection handles every unit axis, and a real dilation gives the stated density.

The measure identity supplies the angular integration factor in the spacelike Fourier norm of the light-ray transform. [Fourier cone complementarity experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3402)

## References

- Truth anchor: `D5/S3/Analysis/SphereAxialLaw.axialLaw_eq`
