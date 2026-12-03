# Six coaxial lines recover the conjugate pair

## Abstract

Which quaternion rotations remain indistinguishable if preparation and readout share one line?

Let p be a nonzero real quaternion, N its squared norm, and v its imaginary part. A readout along a unit vector n projects the imaginary part of p(0,n)p* onto n and divides by N. For a nonunit line representative the definition also divides by its squared length. Write B(p,n) for this scalar and r(p,n)=Re(p)²+(v·n)² for the radius of the phase-blind pilot.

**Theorem 1.1 (Projection, indistinguishability and transverse native readings).**

$$N > 0 \implies F(p, B)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CoaxialHurwitzFingerprint.coaxial_fingerprint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The law F has three parts. First, at a unit n, B(p,n)=1−2|v×n|²/N=2r(p,n)/N−1. Expanding the actual Hamilton product gives the quadratic numerator, and the sum of the squared perpendicular and parallel components gives the second expression.

Second, for another signal q of the same norm, equality on the three coordinate lines and their three pairwise bisectors is equivalent to p being one of q, −q, q* or −q*. This condition is also equivalent to equality on every line. Summing the three coordinate measurements first gives the square of the scalar part. Subtracting gives the three squares of the imaginary components. Each bisector then gives one pairwise product. Together these recover the imaginary vector up to a common sign, including when some components vanish. Scalar sign and vector sign account for the four possibilities, which can coincide.

Third, feed the rotor (1,t,0,0) to the gate whose left and right addresses are the same native trigram. Its three imaginary signs conjugate the x-axis to a signed y or z axis. Reversing all three signs interchanges the two transverse axes. The absolute difference of the two scalar readings is [2t²/(1+t²)] |n_y²−n_z²|. This identity includes t=0 and directions with equal squared transverse coordinates.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CoaxialHurwitzFingerprint.coaxial_fingerprint`
- Dependency: [D5/S3/Geometry/UnitQuaternions/BlindAxisFidelity](BlindAxisFidelity.md)
