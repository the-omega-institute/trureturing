# Finite endpoints of ordered Hamiltonian trajectories

## Abstract

The finite simple endpoint of any ordered wall approach at common Hamiltonian levels.

**Definition 1.1 (A vanishing tail on a time interval).**

Lean statement: `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.ApproachesZero`

*Formalization.* `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.ApproachesZero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a set I of real times and a function y from the reals to the reals, ApproachesZero(I,y) means that for every real ε > 0 there is a u ∈ I such that every t ∈ I with u ≤ t satisfies |y(t)| < ε. The witness ensures I is nonempty and permits an initially unbounded I.

**Theorem 1.2 (Projected velocity in companion coordinates).**

Lean statement: `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.configurationField`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.configurationField` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real polynomial c and phase s = ((w,z),(πw,πz)) with z ≠ 0, the configuration part of the original Hamiltonian field at s equals (πz,πw+wπz). The proof uses the Fréchet derivative of ring inversion at a unit and analyticity of polynomial evaluation in the matrix algebra.

**Theorem 1.3 (Every ordered zero approach reaches a finite simple wall).**

Lean statement: `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.originalEndpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.originalEndpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real polynomial c with c(0) > 0, natural degree greater than two and positive leading coefficient, take any real levels E,J, open convex real set I, phase curve η and σ ∈ {1,−1}. At every t ∈ I write η(t) = ((w,z),(πw,πz)) and assume z ≠ 0, w²−4z > 0, η′(t) equals σ times the original Hamiltonian field at η(t), H(η(t)) = E and F(η(t)) = J. Let ((x(t),y(t)),(p(t),r(t))) = orderedRoots(η(t)). Assume ApproachesZero(I,y).

There exist real T,a,p₀ such that T is the least upper bound of I, a > 0 and p₀²/2+c(a)/a = aE−J. In the left-hand neighborhood filter of T, x(t) tends to a, y(t) tends to zero and p(t) tends to p₀. The centered curve q ↦ η(T−q) satisfies OriginalSide(c,E,J,a,p₀,−σ), including its joint limit of the original base and tangential momentum.

The pole forces the lower root to approach from below. If both roots approach zero from below, the separated level equations force their positive ordered gap to increase near the endpoint, which excludes the double-zero corner.

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.ApproachesZero`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.configurationField`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/OrderedEndpoint.originalEndpoint`
- Dependency: [D5/S3/Geometry/Nijenhuis/ReverseAttachment](ReverseAttachment.md)
