# Complementary Directions and the Least Fill-Time Shift

## Abstract

The best odd lattice probe determines the first affine width for a complementary direction family.

**Theorem 1.1 (The odd-probe criterion for the least shift and its onset).**

$$\begin{aligned}k \le D \land \operatorname{ComplementaryFeasiblePair}\left(L, U, D\right) \Rightarrow\\\operatorname{Nonempty}\left(A\right) \land \exists N, R, p, (\operatorname{LeastFeasibleTicks}\left(L, U, D, N\right)\\\land (\forall r, 2N\left(r+1\right)=2(r+1)D-kr+G\left(r\right))\\\land (\forall r, \operatorname{Even}\left(r\right) \Rightarrow G\left(r\right)=0) \land \operatorname{Odd}\left(R\right) \land (p=1 \lor p=2)\\\land (\forall r, \operatorname{Odd}\left(r\right) \Rightarrow G\left(r\right) \le G\left(R\right) \land (G\left(r\right)=G\left(R\right) \Leftrightarrow R \le r))\\\land (p=1 \Leftrightarrow \exists y \in \mathbb{Z}^{I}, (\forall i \in I, \operatorname{Odd}\left(y_{i}\right)) \land (\forall s \in A, 0 \le \sum_{i \in I} s_{i}y_{i}))\\\land (\forall r, B, a, 0 < r \land 0 < B \Rightarrow\\((\forall b, B \le b \Rightarrow N\left(b+r\right)=N\left(b\right)+a) \Leftrightarrow \operatorname{Divides}\left(p, r\right) \land R \le B \land 2a=(2D-k)r)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ComplementaryFillShift.complementary_fill_shift_classifier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix coarse margins L and U in the rectangular, wall-free Manhattan model. Let I be the bilateral axes, k their number, and D the reachable nearest coarse distance, with k at most D. The feasible sign family A consists of the restrictions to I of the vectors with entries minus one for true directions and plus one for false directions. Assume some feasible Boolean direction and its bitwise complement are both feasible.

LeastFeasibleTicks means that at every positive width the tick N is attained and at most every attainable tick. G(r) is the maximum, over centered probes in the radius-r box, of the minimum dot product with the signs in A. Each probe coordinate is 2t minus r for an integer t between zero and r. At a maximizing probe the minimum is attained by a feasible direction. Its integral savings give the parity needed to turn the timing inequality into equality for twice the least tick.

The pair bounds every probe score above by zero. Zero itself is a probe at even radii. Odd boxes are nested on the odd lattice, so their integer maxima increase to a largest value. That value is zero exactly when an all-odd integer probe satisfies every sign inequality. The first odd radius R attaining the largest value gives the first width for a two-step recurrence. If R is greater than one, width R minus one still has the previous odd-box score and fails that recurrence. The finite affine certificate transfers this first width to every admissible step. A one-step shift occurs exactly when the even and odd tail scores coincide.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ComplementaryFillShift.complementary_fill_shift_classifier`
- Dependency: [D5/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate](OptimalFillShiftCertificate.md)
