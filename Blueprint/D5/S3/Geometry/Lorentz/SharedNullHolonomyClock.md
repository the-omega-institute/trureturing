# A shared spin clock for two null holonomies

## Abstract

Two opposite null spin shears give an exact obstruction to returning a shared positive clock.

Thurston's Geometry and Topology of Three-Manifolds, Section 5.4, gives the adapted fixed points for parabolic isometries. The clock return calculation uses upper and lower unipotent spin matrices in the basis of the two fixed lines.

**Theorem 1.1 (The relative clock pencil under either null shear).**

Lean statement: `D5/S3/Geometry/Lorentz/SharedNullHolonomyClock.null_shear_clock_pencil`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/SharedNullHolonomyClock.null_shear_clock_pencil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any complex shear amplitude and Hermitian two by two clock with real diagonal entries, the determinant of the carried clock minus the pencil parameter times the initial clock is D(t²−2t+1)−|z|²c²t. Here D is the clock determinant and c is its upper or lower diagonal entry for an upper or lower shear respectively. This polynomial identity includes clocks with zero determinant.

**Theorem 1.2 (Sharp shared-clock trace excess with a unique positive ray).**

Lean statement: `D5/S3/Geometry/Lorentz/SharedNullHolonomyClock.shared_clock_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/SharedNullHolonomyClock.shared_clock_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take nonzero complex amplitudes a and b and a Hermitian clock with positive diagonal entries u and v and positive determinant D. Evaluate the two carried-clock pencils at unit argument and divide their negated real parts by D. In the basis of the fixed spinor lines the larger readout is at least |a||b|. Equality holds exactly when the off-diagonal clock entry vanishes and |a|u=|b|v. In particular u=|b| and v=|a| give a positive attaining clock.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/SharedNullHolonomyClock.null_shear_clock_pencil`
- Truth anchor: `D5/S3/Geometry/Lorentz/SharedNullHolonomyClock.shared_clock_minimum`
