# Exact Stabilization Widths in a Complementary Margin Family

## Abstract

A family of complementary rectangles attains arbitrarily large first stabilization widths.

**Theorem 1.1 (The centered grid score and affine shifts in the margin family).**

$$\begin{aligned}0 < m \Rightarrow \operatorname{Nonempty}\left(A\right) \land \exists N, (\operatorname{LeastFeasibleTicks}\left(L, U, D, N\right)\\\land (\forall r, G\left(r\right)=C\left(r\right))\\\land (\forall r, 2N\left(r+1\right)=2(r+1)D-kr+C\left(r\right))\\\land (\forall s, B, a, 0 < s \land 0 < B \Rightarrow\\((\forall b, B \le b \Rightarrow N\left(b+s\right)=N\left(b\right)+a) \Leftrightarrow \operatorname{Divides}\left(p, s\right) \land K \le B \land 2a=(2D-k)s)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ComplementaryMarginOnset.explicit_family_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive integer m, use m plus one bilateral axes. Each left margin is one. The first right margin is m plus one and each remaining right margin is two. Let D be twice m plus one and let k be m plus one. A is the sign family of the directions feasible at D. The function N gives the least attainable whole-block tick at every positive width.

The finite maximin score is denoted by G. Put e equal to zero for odd m and one for even m. The function C is zero at even radii and the negative of the maximum of m minus the radius and e at odd radii, with integer arithmetic. The first width K is m minus e. The least step p is one for odd m and two for even m.

Use positive signs for rightward choices and the centered coordinates r minus twice the probe indices. A feasible sign has positive first sign or has every tail sign positive. The minimum dot product is the smaller of the first coordinate minus the sum of absolute tail coordinates and its negative plus the sum of tail coordinates. In an odd box the first quantity is at most r minus m. The paired signs bound the score above by zero, and when m is even its dot products have odd parity. A probe with all tail coordinates one and leading coordinate the smaller of r and m minus e attains the bound. Reversing both signs and coordinates preserves the dot products, so the centered grid and affine classifiers apply. First widths in this family are unbounded as m increases through odd integers.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ComplementaryMarginOnset.explicit_family_profile`
- Dependency: [D5/S3/Combinatorics/Polycubes/ComplementaryFillShift](ComplementaryFillShift.md)
