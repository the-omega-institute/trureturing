# Affine detector with known gain

## Abstract

An affine scalar detector has an unknown bias and a supplied positive gain. We classify its matched readings and determine the minimum size of a fixed table that identifies every rotation.

**Theorem 1.1 (Exact image and rotation fibers for matched readings).**

$$\begin{aligned}&w=0\Rightarrow F=F0,\\&w_1+w_2\neq0\Rightarrow F=F1,\\&w\neq0 \land w_1+w_2=0\Rightarrow F=F2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.matched_fit_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A and B be the two reading pairs from the coordinate pointers on the reference and transported routes. With j=(1,1), put w=A−B, m=(A+B)/2 and C=g²−‖w‖²/4. For a bias z the centered midpoint is n=m−zj. The two coefficient vectors are d=n+w/2 and v=n−w/2. They both have squared gain g² exactly when n·w=0 and ‖n‖²=C.

The rotation takes v to d. The cosine is d·v/g²=1−‖w‖²/(2g²) and the sine is det(v,d)/g²=det(n,w)/g². This fixes the cosine across a whole rotation fiber.

Let F be the rotation fiber. The first branch F0 is empty if (A₁−A₂)²>2g² and consists of the identity otherwise. In the second branch, orthogonality forces z=(m·w)/(w₁+w₂). The fiber F1 is empty if this bias fails the squared norm equation and consists of the single rotation specified by the cosine and sine above otherwise.

The third branch F2 is empty unless m·w=0 and C≥0. In that feasible case the centered midpoint is n=tj with t=±√(C/2). At C=0 the fiber consists of the half-turn. For C>0 the two sines are nonzero and opposite, giving exactly two distinct inverse rotations.

**Theorem 1.2 (Four or fewer fixed shots always have a collision).**

$$\begin{aligned}&\forall g>0,\quad\forall L,M, |L|+|M|\le4\Rightarrow\\&\exists d_+,d_-,q_+,q_-, G(d_+)=G(d_-)=g^2,\\&q_+\neq q_- \land Y(d_+,q_+)=Y(d_-,q_-)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.four_shot_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed table consists of ordered reference and transported unit-pointer lists L and M. Here G is the detector’s squared gain and Y is the grouped readout for that table. Grouping a table by its two known routes preserves reading equality, including repeated pointers and empty lists. At every supplied gain g>0, there are two detectors of squared gain g² and distinct rotations with identical readings in any table of total length at most four.

If a route has a common perpendicular, use opposite vectors of length g on that route and keep the other route fixed. Both biases are zero. Otherwise each route has two independent pointers. For each route there is a vector pairing to one with both pointers. Opposite small displacements along these vectors are canceled by the bias. The two coefficient pairs have determinants of strictly opposite sign across the two worlds, which excludes a common proper rotation.

Five shots suffice. The design uses the first coordinate pointer, its negative, and the second coordinate pointer on the reference route, then both coordinate pointers on the transported route. The antipodal reference pair fixes the bias. On data from a detector of gain g>0 the calibrated squared gain is g², so the five-shot inverse gives a unique rotation. Together with the fixed-table collision, this makes five the exact minimum. `D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse`

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.four_shot_collision`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.matched_fit_iff`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse`
- Dependency: [D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion](SingleAxisPhaseInversion.md)
