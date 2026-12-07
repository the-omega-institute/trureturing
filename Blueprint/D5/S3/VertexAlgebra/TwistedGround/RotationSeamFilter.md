# Rotation sampling and seam transport

## Abstract

Exact rotation filtering through four ordered seams

All spaces are arbitrary complex modules and the four seam maps may have different source and target spaces. Finite Fourier cancellation and the ordered telescoping identity are classical. These statements do not establish rotation covariance of the actual Q134 attachments, analytic convergence, or a ground projection for the full spectrum.

**Definition 1.1 (Finite sampling average).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.rotationAverage`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.rotationAverage` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a natural sample count N and a family of complex linear maps U(j), rotationAverage is the sum of U(j) over 0 <= j < N, multiplied by the inverse of N in the complex numbers. This definition also covers N=0, when it is zero.

**Theorem 1.2 (Exact character filter).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.rotationAverage_character`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.rotationAverage_character` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N>0, let zeta be a primitive root of order N in the complex numbers, and let e be any natural number. If U(j)x=(zeta^e)^j times x for every 0 <= j < N, the average sends x to x when N divides e and to zero otherwise. The vector x is arbitrary, including zero. The primitive-root divisibility criterion identifies the branch; the geometric-sum identity cancels the other branch. There is no restriction e<N: positive multiples of N are preserved too, so finite sampling alone does not isolate the ground from an unbounded spectrum.

**Definition 1.3 (One seam's averaged discrepancy).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.averagedDifference`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.averagedDifference` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a seam L from E to F and rotation families on its two banks, average the maps Uout(j) composed with L minus L composed with Uin(j). The discrepancy is a linear map from E to F.

**Theorem 1.4 (Move averaging through one seam).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.averaged_difference_eq`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.averaged_difference_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The averaged discrepancy equals the outgoing average composed with L minus L composed with the incoming average. Linearity distributes the finite sum and its common normalization; no covariance assumption is made.

**Theorem 1.5 (Four-stage transport identity).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.four_stage_transport`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.four_stage_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For E0 through E4, consecutive seams L1 through L4 and rotation families U0 through U4, write Ai for the finite average on Ei and Di for the averaged discrepancy Ui(j) Li - Li U(i-1)(j). Then A4 L4 L3 L2 L1 - L4 L3 L2 L1 A0 equals D4 L3 L2 L1 + L4 D3 L2 L1 + L4 L3 D2 L1 + L4 L3 L2 D1. Each composition acts from right to left, preserving the order of all four original factors. The identity holds for every natural N, including zero. It compares averaging after the full attachment with averaging on the incoming side before any seam; each failure of transport is attributed to its own seam with the appropriate preceding and following maps. If all four averaged discrepancies vanish, the two orders agree. Checking these discrepancies for the original marked attachments remains a separate mathematical obligation.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.averagedDifference`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.averaged_difference_eq`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.four_stage_transport`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.rotationAverage`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter.rotationAverage_character`
