# The shared right address selects one transverse square

## Abstract

Which Hopf poles give the same overlap at every common bilateral gate?

The two unit quaternion endpoints have real-imaginary integer pairs (745,144) and (756,65) with the same normalization. Each address acts on both endpoints by the same left unit and conjugated right unit. Rotate the same imaginary pole by those two resulting quaternions and compare the images by their signed Euclidean inner product.

**Theorem 1.1 (Exactly two great circles give address-independent overlap on the unit sphere).**

$$overlapLaw(n, overlap(n))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PairedHopfRightParity.paired_hopf_right_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write C for the difference of 180 squared and 19 squared divided by 181 squared. The common left rotation preserves the inner product. If the product of the right address signs is positive, the overlap is C times the pole energy plus one minus C times the squared j-coordinate. For negative parity the squared k-coordinate appears instead. Uniform gate sampling replaces these two squared coordinates by their average.

All addresses agree exactly when the j-coordinate equals either the k-coordinate or its negative. Each equation cuts the unit pole sphere in a great circle. At the i-axis the overlap is C in every case. At the j-axis the two right parities give one and C. The formula also applies to arbitrary real poles with their squared lengths included.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PairedHopfRightParity.paired_hopf_right_parity`
- Dependency: [D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments](BilateralRouteMoments.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/PairedHopfSupport](PairedHopfSupport.md)
