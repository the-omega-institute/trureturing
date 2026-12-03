# Averaging the squared frame overlap distinguishes both mounts

## Abstract

Can two fixed mounts align the prepared frames at every native gate?

A single input mount and a single output mount are fixed before the common bilateral address is selected. Each of the eight left and eight right addresses acts on both normalized endpoints. The squared quaternion dot product compares the first frame with the mounted second frame and is invariant under a change of sign of either lift.

**Theorem 1.1 (Averaging the squared frame overlap distinguishes both mounts).**

$$mountLaw(p, mean(p))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PairedFrameFixedMounts.paired_frame_fixed_mounts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 64-address uniform mean is a weighted sum of the sixteen products of squared mount coordinates. The coefficients are given by coefficientNumerator divided by four times 575761 squared. Their largest value is 32400/32761 at the scalar-scalar basis pair. The next largest value is one half at the i-i basis pair.

For unit mounts with real components x and y, the difference between 32400/32761 and the mean is at least 32039/65522 times one minus x squared times y squared. The identity mounts attain 32400/32761 at every address. The two projective identity mounts are the only maximizers of the mean, and at least one address of any mounted pair has score at most 32400/32761. The two i-axis mounts have mean one half and attain equality in the stability estimate.

This gives the sharp worst-address projective rotation angle of twice the arccosine of 180/181. The expectations here use the finite uniform gate distribution.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PairedFrameFixedMounts.paired_frame_fixed_mounts`
- Dependency: [D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments](BilateralRouteMoments.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/PairedHopfSupport](PairedHopfSupport.md)
