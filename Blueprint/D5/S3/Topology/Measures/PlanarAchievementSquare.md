# Centered squares in planar achievement sets

## Abstract

An exact uniform radius for squares centered at half the sum of planar blocks.

Problem 27 of the achievement-set survey asks for sufficient conditions for nonempty planar interior. Fix invertible planar coordinates and use the sup norm of the coordinate pair. Each block has two vectors, a(n, false) and a(n, true), and the exponents start at zero.

NearCorners(q, δ, a) means that for every n and each of the four sign pairs (s, t), the signed block s a(n, false) + t a(n, true), divided by q^n, is within sup distance δ of (s, t). The two signs can be chosen independently at every index.

AbsSummable(a) means that the sum of the norms over all term indices is finite. The achievement set consists of the actual sums of subseries over arbitrary subsets of those indices. The center is half the total sum. A closed ball in these coordinates is the axis-aligned closed square with the stated radius.

**Theorem 1.1 (Exact uniform centered radii).**

$$\begin{aligned}0<q<1, 0\leq delta \Rightarrow \\(\forall a, \operatorname{NearCorners}\left(q, delta, a\right) \Rightarrow \operatorname{AbsSummable}\left(a\right)) \land \\(\forall r, 0\leq r \Rightarrow ((\forall a, \operatorname{NearCorners}\left(q, delta, a\right) \Rightarrow \operatorname{closedBall}\left(\operatorname{center}\left(a\right), r\right) \subseteq \operatorname{achievement}\left(a\right)) \Leftrightarrow (delta\leq2q-1 \land r\leq \frac{1-delta}{2(1-q)})))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/PlanarAchievementSquare.uniform_centered_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Szymon Głąb and Franciszek Prus-Wiśniowski (2025). *Achievement sets — current results and open problems*. URL: <https://arxiv.org/abs/2512.17285v1>.

*Commentary.*

Adding or subtracting two signed block sums recovers twice each individual vector. Each such sum has norm at most (1 + δ) q^n, which gives absolute convergence for every nonnegative error bound.

Replace each Boolean choice e by the sign 2e − 1. A point x is a Boolean subsum exactly when twice x minus twice the center is the sum of a signed series over the blocks. Grouping the original indexed subseries in pairs preserves its sum by absolute convergence.

Put R = (1 − δ)/(1 − q). When δ ≤ 2q − 1, every residual of norm at most R lies within R − 1 of the corner with matching coordinate signs, since R ≥ 2. The corresponding normalized signed block lies within δ of that corner. The distance to the block is at most R − 1 + δ = qR, so subtracting it and dividing by q gives the next residual in the same square. The unnormalized residual tends to zero as q^n. The affine relation with Boolean subsums halves the resulting radius. The radius is positive even at δ = 2q − 1, which gives the sufficient condition for interior.

For a sharp radius bound, take the two axial vectors of length (1 − δ) q^n in each block. Every first coordinate of a signed sum has absolute value at most (1 − δ)/(1 − q). A centered square of any larger radius has an axial point beyond the corresponding Boolean bound.

Above the threshold take d = min(δ, q). Because δ ≥ 0 and q > 0, we have 0 ≤ d ≤ δ, and 2q − 1 < d < 1 follows from δ > 2q − 1 and q < 1. Take the two axial vectors of length 1 + d in the first block and length (1 − d) q^n at each later index n. Their normalized errors are d. The first coordinate of the signed tail has magnitude at most q(1 − d)/(1 − q), strictly less than the first coordinate magnitude 1 + d of the head. Thus no signed choice gives zero and the Boolean set misses its center.

At q = 1/2 and δ = 0, the largest guaranteed radius is 1. For 0 < q < 1/2 the axial example with d = 0 misses its center even at δ = 0. The threshold for interior anywhere and the shared-digit geometric classification of Problem 28 remain open here.

## References

- Truth anchor: `D5/S3/Topology/Measures/PlanarAchievementSquare.uniform_centered_square`
