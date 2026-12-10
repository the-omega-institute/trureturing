# Uniform remainder in the displacement

## Abstract

Quadratic expansion along stationary slices

**Theorem 1.1 (The baseline coefficient controls nearby stationary slices).**

Lean statement: `D5/S3/Analytic/Asymptotics/StationarySliceTaylor.stationary_slice_remainder`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/StationarySliceTaylor.stationary_slice_remainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let F be a real function of two real variables, twice continuously differentiable at (0,0). Assume that for q tending to zero from above, F(0,q) − F(0,0) = Uq² + o(q²). Let real functions a(δ) and b(δ) tend to zero as δ tends to zero from above. Assume the derivative of y ↦ F(δ,y) vanishes at a(δ) for all sufficiently small positive δ. Then F(δ,b(δ)) − F(δ,a(δ)) = U(b(δ) − a(δ))² + o((b(δ) − a(δ))²) in the same limit.

The right-hand baseline expansion forces the first slice derivative at the origin to vanish and the second to equal 2U. Taylor's theorem on the interval between the endpoints gives the value difference with the second derivative evaluated at an intermediate point. Joint continuity controls these derivatives as the intervals shrink toward the origin. If the interval has zero length, both the value difference and the remainder are zero.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/StationarySliceTaylor.stationary_slice_remainder`
