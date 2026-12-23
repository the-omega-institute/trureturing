# An Explicit Stabilization Width for Cooperative Fill Time

## Abstract

The number of bilateral axes determines a sufficient period and stabilization width.

**Theorem 1.1 (A dimension-only bound for the recurrence).**

$$\begin{aligned}k \le D \land \operatorname{FeasibleNonempty}\left(L, R, D\right) \Rightarrow 0 < q \land \operatorname{Even}\left(q\right) \land\\\exists v \in Q, \operatorname{MinimizesNormOne}\left(v, Q\right) \land\\\exists N, \operatorname{LeastFeasibleTicks}\left(L, R, D, N\right) \land\\(\forall w, 0 < w \Rightarrow N\left(w\right)+q\operatorname{Rate}\left(D, k, v\right) \le N\left(w+q\right)) \land\\\forall w, K \le w \Rightarrow N\left(w+q\right)=N\left(w\right)+q\operatorname{Rate}\left(D, k, v\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod.effective_optimal_fill_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the coarse margins and a reachable nearest distance D at least the number k of bilateral axes. Let M be the least common multiple of the positive integers through (k+1) factorial. Set q=2M and K=3kM+1. Here Q is the convex hull of the feasible signs, v minimizes the L1 norm on Q, and Rate(D,k,v)=D-k/2+NormOne(v)/2. At every positive width, N is attained by an admissible whole-block source configuration and is a lower bound on all such full-target ticks.

At each vertex of the score polytope, select k+1 linearly independent active rows. The rows are integral with entries of magnitude at most one. The determinant bound therefore places every vertex on the grid with denominator M. The score gap of every nonmaximizing vertex is at least 1/M.

For the step from width w to w+q, start with an optimal lattice probe at radius w-1+q. Its score deficit is at most k. A scaled convex combination of affinely independent vertices represents the probe with total weight w-1+q and at most kM weight on nonmaximizing vertices. At most k+1 of the vertices maximize the score because they lie in a k-dimensional hyperplane. At w≥K, their total weight is at least (k+1)q, so one has weight at least q. Subtract its q-fold vector. The remaining combination satisfies the constraints at radius w-1, and each subtracted coordinate is an even integer. The forward translation and this predecessor give equality in the score recurrence. The least tick inherits the recurrence through the finite timing criterion.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod.effective_optimal_fill_period`
- Dependency: [D5/S3/Combinatorics/Polycubes/FillTimePeriodicity](FillTimePeriodicity.md)
