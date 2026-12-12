# Squared overlaps at fixed oriented Bargmann trace

## Abstract

Fixed oriented Bargmann traces have exact labeled edge fibers and overlap intervals.

**Definition 1.1 (Squared overlap).**

Lean statement: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.squaredOverlap`

*Formalization.* `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.squaredOverlap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real Bloch vectors r and s the edge weight is (1 + r·s)/2.

**Definition 1.2 (Ordered Bloch realization).**

Lean statement: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.Realizes`

*Formalization.* `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.Realizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Three real three-coordinate vectors must each have self dot product one. Their ordered C129QubitBargmann.tripleBargmann trace is z, with edge weights u, v and t in cyclic order.

**Theorem 1.3 (Exact labeled edge fiber).**

Lean statement: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.labeled_edges_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.labeled_edges_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write x=Re z, y=Im z, S=1+2x and w=x²+y². A labeled triple (u,v,t) is realized exactly when all three weights belong to [0,1], u+v+t=S and uvt=w. For u>0 the remaining weights are the two roots of X²−(S−u)X+w/u. Both labelings are attained at the same oriented z, with one labeling when the roots coincide. For u=0 the trace is zero and the remaining pair is any (v,1−v) with v in [0,1].

The existing Bloch trace formula gives the sum and the signed scalar triple product 4y. The square of this volume equals the real Gram determinant. For the converse put a=2u−1, b=2v−1, c=2t−1 and k=√(1−a²). For k>0 use vectors (0,0,1), (k,0,a), ((b−ac)/k,4y/k,c). Their volume is 4y with its sign preserved. When k=0 the equations force b=ac and y=0, and the third vector can be (√(1−c²),0,c).

**Theorem 1.4 (Guarded cubic criterion).**

Lean statement: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.first_overlap_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.first_overlap_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lin Zhang (2026). *Exact probability laws of random inner products: Dirichlet splines, overlaps, uncertainty, and Bargmann invariants*. DOI: [10.48550/arXiv.2610.25196](https://doi.org/10.48550/arXiv.2610.25196). URL: <https://arxiv.org/html/2610.25196v1#S6.SS2>.

*Commentary.*

A first edge u is possible exactly when 0≤u≤1, u≤S, x≤1 and 4w≤u(S−u)². When 0≤u<1 the other inequalities imply x≤1. For u=1 the trace must be real and belong to [0,1]. For example, z=2 and u=1 satisfy the other inequalities and violate x≤1.

For u>0 the cubic inequality is the quadratic discriminant condition. The sum is nonnegative and at most two, and (1−v)(1−t)=((x−u)²+y²)/u. These inequalities keep both roots in the edge interval. The zero-edge realization follows from the labeled fiber.

In Section 6.2, Zhang gives the conditional ellipse in Equation (6.7) and rewrites it as a cubic inequality in the squared overlap immediately afterward. The present criterion includes the orthogonal and coincident cases and the real-part guard.

**Theorem 1.5 (Unique interval endpoints).**

Lean statement: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.overlap_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.overlap_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lin Zhang (2026). *Exact probability laws of random inner products: Dirichlet splines, overlaps, uncertainty, and Bargmann invariants*. DOI: [10.48550/arXiv.2610.25196](https://doi.org/10.48550/arXiv.2610.25196). URL: <https://arxiv.org/html/2610.25196v1#S6.SS2>.

*Commentary.*

Assume z is realized. With g(u)=u(S−u)², the lower endpoint is the unique root of g(u)=4w in [0,S/3], and the upper endpoint is the unique root in [S/3,min(1,S)]. All and only the weights in the closed interval between them are realized. The cubic increases strictly on the first branch and decreases strictly on the second when that branch has positive length. At z=0 the endpoints are 0 and 1. Zhang uses the interior root interval in the proof of Theorem 6.3.

**Theorem 1.6 (Equal edges at the threshold).**

Lean statement: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.equal_edges_at_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.equal_edges_at_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If x≤1 and 27w=S³, the only labeled edge triple is (S/3,S/3,S/3). The factorization 4S³−27g(u)=(S−3u)²(4S−3u) forces equality. The signed Bloch reconstruction realizes the equal weights. For the octant value (1+i)/4, the existing coordinate witness attains the trace and the equality forces all three squared overlaps to be 1/2.

## References

- Truth anchor: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.Realizes`
- Truth anchor: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.equal_edges_at_threshold`
- Truth anchor: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.first_overlap_iff`
- Truth anchor: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.labeled_edges_iff`
- Truth anchor: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.overlap_interval`
- Truth anchor: `D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap.squaredOverlap`
- Dependency: [D5/S3/Quantum/Information/GroupInvariantPsi/C129QubitBargmann](C129QubitBargmann.md)
