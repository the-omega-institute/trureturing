# The trace and axial coefficient seen by a small-circle scan

## Abstract

Which part of a symmetric quadratic form does a third-turn scan of a small circle retain?

Choose an orthonormal frame with the observation axis first. A real symmetric form Q has axial coefficient A and trace T in this frame. At signed curvature k and phase t the unit vector is (k, cos t, sin t) divided by the square root of 1+k². Write M(Q,k,t) for the mean of the three values of Q at phases t, t+2π/3 and t−2π/3. Define C(Q,k)=(T+(2k²−1)A)/(2(1+k²)).

**Theorem 1.1 (Three samples determine the exact mean and the same-trace collision criterion).**

$$M(Q,k,t) = C(Q,k) \land E(Q,k,t)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ThreePhaseLatitude.three_phase_latitude_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here E(Q,k,t) states that for every real symmetric form P of the same trace as Q and every phase u, M(Q,k,t)=M(P,k,u) if and only if 2k²=1 or the axial coefficients of P and Q agree. The two scans can start at different phases.

Expanding the three samples cancels both mixed axial terms and the mixed tangent term. The squared cosines and squared sines each sum to three halves. The axial square remains unchanged. At k=5 this gives (T+49A)/52, while at 2k²=1 it gives T/3. For the forms with diagonal entries (1,0,0) and (0,1,0), curvature five gives 25/26 and 1/52 respectively.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ThreePhaseLatitude.three_phase_latitude_mean`
