# Convex Separation and Optimal Cooperative Fill Time

## Abstract

The convex hull of feasible sign directions determines the large-width full-block timing rate.

**Theorem 1.1 (The origin criterion for the margin-threshold family).**

$$\operatorname{Complementary}\left(L, R, D\right) \Leftrightarrow 0 \in \operatorname{ConvexHull}\left(L, R, D\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ConvexFillRate.complementary_iff_origin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite feasible sign vectors live on the axes with two positive margins. Their convex hull contains zero precisely when a direction and its reversal both have capacity at least D. A complementary pair gives the midpoint zero. When none exists, the difference R-L between right and left margins gives a linear functional at least one on each feasible sign. It separates the convex hull from zero.

**Theorem 1.2 (Uniform finite-width bounds and the normalized fill-time limit).**

$$\begin{aligned}k \le D \land \operatorname{FeasibleNonempty}\left(L, R, D\right) \Rightarrow \exists v \in Q, \operatorname{MinimizesNormOne}\left(v, Q\right) \land\\(\operatorname{Complementary}\left(L, R, D\right) \Leftrightarrow \operatorname{NormOne}\left(v\right)=0) \land \exists N, \operatorname{LeastFeasibleTicks}\left(L, R, D, N\right) \land\\(\forall w, 0 < w \Rightarrow w\operatorname{Rate}\left(D, k, v\right) - \frac{\operatorname{NormOne}\left(v\right)}{2} \le N\left(w\right) \le w\operatorname{Rate}\left(D, k, v\right) + \frac{k - \operatorname{NormOne}\left(v\right)}{2}) \land\\\operatorname{NormalizedTimingTendsTo}\left(N, \operatorname{Rate}\left(D, k, v\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ConvexFillRate.optimal_fill_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix left and right margins and let k count the bilateral axes. Let D be the nearest coarse distance. The finite timing criterion assigns at least one coarse-distance unit to each bilateral axis, requiring D at least k. With two bilateral axes of unit margins, D=1 and w=4, the optimal tick is 2, while the convex estimate would give an upper bound of 1. The feasible sign family must be nonempty. Otherwise neither a source configuration at distance D nor a minimum-norm point exists. Call its convex hull Q. For v in Q of minimum L1 norm, write delta for its norm and rho for D-k/2+delta/2. One such v supplies the same delta at every width. A complementary pair exists exactly when delta is zero.

For each positive integer block width w, N(w) is the least tick at which some admissible whole-source configuration has fully filled the target in the wall-free rectangular model. This tick lies between w rho-delta/2 and w rho+(k-delta)/2. Its ratio to w converges to rho.

For positive delta, use geometric Hahn-Banach separation of Q from the open L1 ball of radius delta. The dual functional has each coefficient bounded by one and evaluates to at least delta throughout Q. At delta zero use the zero functional. A scaled negative functional rounds into the centered width-w grid with error at most one per coordinate. The resulting support estimate loses at most k in twice the savings. In the other direction the minimizing point v gives a sufficient support bound on every grid probe. Apply the exact finite timing criterion.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ConvexFillRate.complementary_iff_origin`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ConvexFillRate.optimal_fill_rate`
- Dependency: [D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity](OddBoundaryCapacity.md)
