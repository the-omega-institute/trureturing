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

**Theorem 1.2 (The same onset for an even integral optimal-probe step).**

$$\begin{aligned}k \le D \land \operatorname{FeasibleNonempty}\left(L, R, D\right) \land 0 < p \land \operatorname{Even}\left(p\right) \land \operatorname{OptimalScoreProbe}\left(L, R, D, x\right) \land \operatorname{EvenIntegralProbe}\left(p, x\right) \Rightarrow\\\exists v \in Q, \operatorname{MinimizesNormOne}\left(v, Q\right) \land\\\exists N, \operatorname{LeastFeasibleTicks}\left(L, R, D, N\right) \land\\(\forall w, 0 < w \Rightarrow N\left(w\right)+p\operatorname{Rate}\left(D, k, v\right) \le N\left(w+p\right)) \land\\\forall w, K \le w \Rightarrow N\left(w+p\right)=N\left(w\right)+p\operatorname{Rate}\left(D, k, v\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod.optimal_fill_period_of_even_optimal_probe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the fixed margins, reachable D at least k and K=3kM+1 from the preceding theorem. Let A consist of the reversed feasible signs. An optimal score vector x satisfies the score polytope constraints: absolute probe coordinates at most one, absolute score at most k, and score at most each sign dot product. Its score x(none) is maximal on this polytope. Call a positive even step p certified by x when every p times probe coordinate is an even integer. The same least tick and convex rate then give the forward inequality for all positive widths and equality from K with p in place of q.

Scaling x by p yields a parity-grid probe. The minimum over the sign rows equals p times the continuous optimum, and this minimum is an even integer. Translating probes gives monotonicity of the score after subtracting its linear rate. Starting at radius at least K-1, the known q recurrence returns this correction to its original value after p q. The p steps in between must preserve it. The exact timing criterion transfers the result.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod.effective_optimal_fill_period`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod.optimal_fill_period_of_even_optimal_probe`
- Dependency: [D5/S3/Combinatorics/Polycubes/FillTimePeriodicity](FillTimePeriodicity.md)
