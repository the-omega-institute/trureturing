# The minimizing design at a positive scale

## Abstract

Uniqueness of the three-point anchored Nyman optimum

**Theorem 1.1 (Strict convexity and the unique minimizing design).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_anchored_unique_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_anchored_unique_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephen Boyd and Lieven Vandenberghe (2004). *Convex Optimization*. URL: <https://web.stanford.edu/~boyd/cvxbook/>.

*Commentary.*

For each scale 0 < t ≤ 1 and known multiplicity bound three, take depths 0, tx, ty with 0 < x < y ≤ 1. The inverse recovery matrix acts on signed errors in the three original readings measured in the maximum norm. On the boundary y = 1, its norm scaled by πt³ is strictly convex in x ∈ (0, 1). Exactly one ordered pair (x, y) minimizes this cost over all admissible designs.

At y = 1, subtract t²/2 from the exact scaled norm and divide by the positive factor 8 − 2t. With s = √(1 − tx), the result is (1 + s)/(x²(1 − x)) − t/(4x). The rational part splits into 1/x² + (1 − t/4)/x + 1/(1 − x). Since 1 − tx = t(1 − x) + 1 − t, the contribution of s splits into t/(x²s) and (1 − t)/(x²(1 − x)s).

The denominators use positive affine factors on the entire interval. Negative logarithms of those factors are convex. Applying the increasing convex exponential shows that each term is convex, with strict convexity supplied by 1/x². The final term has coefficient zero when t = 1, so the argument includes the endpoint. The attained minimum is already known to occur at y = 1. Strict convexity then identifies all minimizers with the same ordered pair.

**Theorem 1.2 (The minimizing inner ratio strictly increases with scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_anchored_optima_strictly_ordered`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_anchored_optima_strictly_ordered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two scales 0 < s < t ≤ 1 and a minimizing ordered pair at each scale for the original inverse-matrix cost. Both outer ratios equal one. The inner ratio at s is strictly smaller than the inner ratio at t.

Write F(t, x) for the normalized boundary cost above. Rationalizing the square roots gives F(t, x) − F(s, x) = −(t − s) times the sum 1/[x(1 − x)(√(1 − sx) + √(1 − tx))] + 1/(4x). Write R for the sum of the two roots. For 2/3 ≤ x < 1, both roots are positive and R ≤ 2. Since R′ ≤ 0 and 4(2x − 1) > (1 − x)²R, the derivative of the displayed sum is strictly positive.

Each minimum is attained in 2/3 < x < 1. A reversed order would contradict strict decrease of the cost difference together with both minimizing inequalities. Equal ratios would force both first derivatives to vanish, contrary to the negative derivative of the cost difference. The normalization is by a positive factor at each scale, and the argument includes t = 1.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_anchored_optima_strictly_ordered`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_anchored_unique_optimum`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling](AnchoredOptimalSampling.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability](AnchoredSamplingStability.md)
