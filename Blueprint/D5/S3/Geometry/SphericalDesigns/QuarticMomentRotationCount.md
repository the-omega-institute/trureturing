# Counting directions and rotations by quartic moments

## Abstract

A quartic moment identity needs at least (n - 1)(n + 2)/2 directions, and positively weighted rotations that erase every quadrupole number at least nine.

**Theorem 1.1 (Directions in a quartic moment identity).**

$$\begin{aligned}&(\forall i, 0<w_{i}) \land (\exists i, v_{i}\neq 0)\\&\land (\forall x\in\mathbb{R}^{n}, \sum_{i=1}^{N}w_{i}(v_{i}\cdot x)^{4}=(x\cdot x)(x\cdot Bx))\\&\quad\implies (n-1)(n+2)\le 2N\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/SphericalDesigns/QuarticMomentRotationCount.quartic_moment_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here n and N are natural numbers, the index i runs over N values, and vectors have n real coordinates. For n = 0 there is no nonzero vector, so the hypotheses fail. The matrix B need not be symmetric, since only its quadratic form enters.

Let A be a traceless symmetric matrix with (v_i, A v_i) = 0 for every i. Take an orthonormal basis u_j of eigenvectors of A with eigenvalues l_j, and put b_j = (u_j, B u_j). The identity at u_j gives the sum of w_i (v_i, u_j)^4 as b_j, so b_j is at least 0. Evaluating the identity at u_j + u_k and u_j - u_k gives, for distinct j and k, the sum of w_i (v_i, u_j)^2 (v_i, u_k)^2 as (b_j + b_k)/6.

Every b_j is positive. If b_j = 0, then every v_i is orthogonal to u_j, so the mixed sums vanish and every b_k is zero. Then every v_i is orthogonal to the whole basis, which contradicts the hypothesis that some v_i is not zero.

Expanding (v_i, A v_i) in the basis and using that the l_j add up to zero, the sum of w_i (v_i, A v_i)^2 equals 2/3 of the sum of l_j^2 b_j. The left side is zero, so every l_j is zero and A = 0. Hence a symmetric matrix is determined by its trace and the N numbers (v_i, A v_i). This gives n(n + 1)/2 at most N + 1, which is the stated bound.

Some v_i must be nonzero, because N = 1, v_1 = 0 and B = 0 satisfy the identity in every dimension.

**Theorem 1.2 (Nine rotations are least for the quadrupole).**

$$\begin{aligned}&(\forall N, 0<N\implies \forall w\in\mathbb{R}^{N}, (\forall i, 0<w_{i})\implies \forall R\in\operatorname{O}(3)^{N},\\&\quad (\forall Q, \operatorname{IsQuadrupole}(Q)\implies \sum_{i=1}^{N}w_{i}R_{i}QR_{i}^{\operatorname{T}}=0)\implies 9\le N)\\&\land \exists R\in\operatorname{SO}(3)^{9}, \forall Q, \operatorname{IsQuadrupole}(Q)\implies \sum_{i=1}^{9}R_{i}QR_{i}^{\operatorname{T}}=0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/SphericalDesigns/QuarticMomentRotationCount.nine_least_quadrupole_erasure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here O(3) and SO(3) are the real orthogonal and special orthogonal groups. IsQuadrupole(Q) means that Q is a real symmetric 3 by 3 matrix of trace zero. The first clause allows improper transformations and arbitrary positive weights. The second clause attains the bound with proper rotations and equal weights.

For the bound, replace R_i by det(R_i) R_i, which acts in the same way on matrices. Euler angles write it as the action of a unit quaternion q_i. For a quaternion x with rotation-scaling matrix T(x), the trace of the map induced by the transpose of T(x) times R_i on the traceless symmetric matrices is 16 t^4 - 12 t^2 |x|^2 + |x|^4 with t = (q_i, x). The weighted sum of these traces is zero, so the sum of w_i (q_i, x)^4 equals |x|^2 times a quadratic form in x. The first theorem with n = 4 gives 18 at most 2N.

For the nine rotations, let a be a third turn about the third coordinate axis and b the cyclic permutation of the coordinates, and take the products a^j b^k with j and k from 0 to 2. Averaging a traceless symmetric Q over the powers of b leaves a multiple of the matrix with zeros on the diagonal and ones elsewhere. Averaging that matrix over the powers of a gives zero.

The condition that N is positive excludes the empty sum. Positive weights are used in the proof, and nothing is claimed for signed weights.

## References

- Truth anchor: `D5/S3/Geometry/SphericalDesigns/QuarticMomentRotationCount.nine_least_quadrupole_erasure`
- Truth anchor: `D5/S3/Geometry/SphericalDesigns/QuarticMomentRotationCount.quartic_moment_card`
- Dependency: [D5/S3/Geometry/UnitQuaternions/SU2EulerCover](../UnitQuaternions/SU2EulerCover.md)
