# The addressed quaternion second moments

## Abstract

How does the native bilateral gate average a displacement between two routes?

A native address denotes a quaternion with real part one half and independent signs on the three imaginary halves. Select a left and a right address uniformly. Each acts on the same four-coordinate displacement, by left multiplication and conjugated right multiplication respectively.

**Theorem 1.1 (Every native address gives a quaternion of squared norm one).**

$$\operatorname{normSq}\left(\operatorname{unit}\left(r\right)\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments.unit_normSq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the four coordinates contributes one quarter to the squared norm. Flipping an address sign changes the corresponding imaginary coordinate. Replacing the quaternion by zero makes its squared norm zero.

**Theorem 1.2 (The uncentered second moment is isotropic at every right address).**

$$momentLaw(e, momentRead(e))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments.bilateral_route_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d denote the displacement and R the chosen right unit. At fixed R the eight left addresses have mean one half of d times the quaternion conjugate of R. Each diagonal entry of their uncentered second moment is one quarter of the squared norm of d, and all off-diagonal entries vanish. Averaging over the eight right addresses preserves that tensor and gives mean d/4. Centering the complete gate law subtracts the outer product of d with itself divided by sixteen.

An independent fair choice of displacement sign makes the mean zero and keeps the uncentered second moment. For the two equal-time endpoints with integer pairs (745,144) and (756,65), the normalization is the square root of 575761. The squared norms of their half-sum and half-difference are 361/362 and 1/362. The half-difference therefore contributes 1/1448 on each of the four diagonal entries.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments.bilateral_route_moments`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments.unit_normSq`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance](HurwitzAxisCovariance.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/QuaternionQuarticFrame](QuaternionQuarticFrame.md)
