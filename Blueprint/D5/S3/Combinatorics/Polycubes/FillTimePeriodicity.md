# Eventual Periodicity of Optimal Cooperative Fill Time

## Abstract

The bounded correction to the convex full-block timing rate is eventually periodic.

**Theorem 1.1 (Exact recurrence for all sufficiently large widths).**

$$\begin{aligned}k \le D \land \operatorname{FeasibleNonempty}\left(L, R, D\right) \Rightarrow \exists v \in Q, \operatorname{MinimizesNormOne}\left(v, Q\right) \land\\\exists N, \operatorname{LeastFeasibleTicks}\left(L, R, D, N\right) \land\exists q, 0 < q \land \operatorname{Even}\left(q\right) \land\\(\forall w, 0 < w \Rightarrow N\left(w\right)+q\operatorname{Rate}\left(D, k, v\right) \le N\left(w+q\right)) \land\\\exists K, \forall w, K \le w \Rightarrow N\left(w+q\right)=N\left(w\right)+q\operatorname{Rate}\left(D, k, v\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FillTimePeriodicity.eventual_optimal_fill_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the coarse rectangular margins and a reachable nearest distance D in the wall-free whole-block model. When D is at least k, every feasible direction has a witnessing offset at distance D with nonzero displacement of the prescribed sign on each of the k bilateral axes. Reachability gives a nonempty family of feasible signs and a minimum-norm point v of their convex hull Q. The rate is rho=D-k/2+NormOne(v)/2. At each positive integer width w, N(w) is the least tick attained by an admissible source configuration.

Take a rational optimizer of the continuous sign problem on the unit cube. An extreme point of the maximizing face has active constraint rows of full column rank. A nonzero vector in their kernel would give opposite feasible perturbations, contradicting extremeness. The integer Gram matrix of the active rows is positive definite, and its adjugate clears denominators.

Doubling a common denominator gives a positive even width increment q. The associated integer translation preserves coordinate parity in the doubled centered probe grid. It guarantees a one-sided increment of the finite support value. In each residue class modulo q, the nonnegative scaled correction is integer and nonincreasing, so it is constant from its first minimum onward. The exact timing criterion converts this into a least-tick advance by at least q times rho at every positive width, with equality once the correction stabilizes. The uniform error bound identifies the increment. No numerical upper bound for the onset or least period is asserted.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FillTimePeriodicity.eventual_optimal_fill_period`
- Dependency: [D5/S3/Combinatorics/Polycubes/ConvexFillRate](ConvexFillRate.md)
