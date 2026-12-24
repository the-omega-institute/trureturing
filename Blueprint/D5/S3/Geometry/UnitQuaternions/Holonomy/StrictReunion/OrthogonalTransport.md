# Transport between orthogonal unit quaternions

## Abstract

Round transport along an orthogonal quarter arc.

**Theorem 1.1 (Parallel field and its final tangent).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/OrthogonalTransport.round_orthogonal_arc_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/OrthogonalTransport.round_orthogonal_arc_transport` (`✓ std3`). ∎

*Citation.* Theodore Shifrin (2021). *Differential Geometry: A First Course in Curves and Surfaces*. URL: <https://math.franklin.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf>.

*Commentary.*

The round arc between orthogonal unit quaternions p and q is cos(t)p + sin(t)q for t between zero and π/2. The component of a tangent orthogonal to the arc plane stays fixed. The component along the arc velocity follows that velocity. The transported field stays tangent and its ambient derivative is normal to the sphere. The source explains the construction on the two-sphere. The quaternion proof gives the same construction on the three-sphere. The endpoint formula supplies the three arc transports in the strict native reunion calculation.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/OrthogonalTransport.round_orthogonal_arc_transport`
