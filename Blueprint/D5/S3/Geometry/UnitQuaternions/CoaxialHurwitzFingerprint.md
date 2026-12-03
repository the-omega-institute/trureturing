# Five coaxial lines recover the conjugate pair

## Abstract

Which quaternion rotations remain indistinguishable if preparation and readout share one line?

Let p be a real quaternion, N its squared norm, and v its imaginary part. On a nonzero axis n, the coaxial readout B(p,n) projects the imaginary part of p(0,n)p* onto n and divides by N times the squared length of n. Let r(p,n)=Re(p)²+(v·n)².

**Theorem 1.1 (Projection, indistinguishability and transverse native readings).**

$$N > 0 \implies F(p, B)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CoaxialHurwitzFingerprint.coaxial_fingerprint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The law F has three parts. For any unit axis n, B(p,n)=1−2|v×n|²/N=2r(p,n)/N−1.

For every real quaternion q with the same squared norm as p, equality on e_y, e_z and the three pairwise sums e_x+e_y, e_x+e_z and e_y+e_z is equivalent to p being one of q, −q, q* or −q*. This condition is equivalent to equality of the scalar readout on every axis. Write s for the difference of squared scalar parts. The five equations and equal norms give the difference of imaginary Gram matrices as s times the symmetric matrix with rows (1,−1,−1), (−1,−1,0) and (−1,0,−1). Its determinant is 3s³. The difference of two rank-one matrices has rank at most two, so s vanishes. The scalar squares and imaginary Gram matrices then coincide, giving the listed sign choices, including when components vanish.

For every native address, real parameter t and unit axis n, apply the equal-address gate to (1,t,0,0). Compare this output with that obtained when all three imaginary address signs are reversed. The absolute difference of the scalar readings is [2t²/(1+t²)] |n_y²−n_z²|. The two gated imaginary parts are supported on opposite transverse coordinate axes.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CoaxialHurwitzFingerprint.coaxial_fingerprint`
- Dependency: [D5/S3/Geometry/UnitQuaternions/BlindAxisFidelity](BlindAxisFidelity.md)
