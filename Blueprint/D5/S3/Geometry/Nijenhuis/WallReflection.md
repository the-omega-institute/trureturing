# Physical wall reflection and endpoint asymptotics

## Abstract

Physical wall reflection and endpoint asymptotics.

**Theorem 1.1 (The two physical germs at each admissible simple wall state).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.simpleWallReflection`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/WallReflection.simpleWallReflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unique germs at the same wall point, levels and tangential covector lie on opposite sides of physical time. In companion coordinates their projected velocity rays are the positive and negative rays of (1,−a), normalized by any continuous, absolutely homogeneous positive speed on that line. This includes the speed of any smooth positive-definite auxiliary metric. The line is the separated transverse direction and is normal for the Hamiltonian metric. The magnitude of the original dz momentum tends to infinity. The physical clock divided by the cube of the lifted time tends to c(0)/(6a²). On each physical side, the cube of the inward transverse displacement divided by the square of the time distance tends to 9c(0)/(2a²).

**Theorem 1.2 (Reflection at any ordered wall approach).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.originalWallReflection`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/WallReflection.originalWallReflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Problem 16 of Bolsinov–Konyaev–Matveev, arXiv:2611.39065v1, §4.3, asks about a hit of the lower zero-eigenvalue wall. The monic quintic with c(0)>0 satisfies the growth hypotheses for every fixed real pair of levels. Every such approach has a finite simple endpoint. The centered incoming and unique outgoing germs have the same levels and limiting wall covector, and either choice of the signed wall momentum realizes both germs via the exact integral clock. Their normalized projected velocities are antipodal, and their original normal covectors diverge. The result includes p=0 and requires no simplicity of the vanishing separation polynomial at the tangential root.

**Theorem 1.3 (Compatibility of the signed lifts).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.signed_lifts_compatible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/WallReflection.signed_lifts_compatible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical change (u,P)↦(−u,−P) identifies opposite lifts around their common wall time. Their physical clocks and inverses agree locally. Their projections agree as original physical germs.

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.originalWallReflection`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.signed_lifts_compatible`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.simpleWallReflection`
- Dependency: [D5/S3/Geometry/Nijenhuis/OrderedEndpoint](OrderedEndpoint.md)
