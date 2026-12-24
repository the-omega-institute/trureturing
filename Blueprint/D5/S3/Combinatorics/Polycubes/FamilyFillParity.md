# Exact Parity Correction for the Asymmetric Fill Family

## Abstract

The asymmetric margin family has an exact optimum at every positive width.

**Theorem 1.1 (The least full-target tick for each width).**

$$\begin{aligned}3 \le m \land 0 < w \Rightarrow (\operatorname{FamilyFeasibleBy}\left(m, w, \operatorname{FamilyTick}\left(m, w\right)\right) \land\\(\forall n, \operatorname{FamilyFeasibleBy}\left(m, w, n\right) \Rightarrow \operatorname{FamilyTick}\left(m, w\right) \le n))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FamilyFillParity.family_exact_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let m be at least three. Take m+1 bilateral axes with all left margins one, right margins m on the first axis and two on every other axis, and nearest coarse distance 2m+1. The model is a wall-free rectangle with synchronous closed face-neighbor propagation from whole source blocks. FamilyFeasibleBy means that one admissible in-box source family with that nearest Manhattan distance fills every target cell by the specified tick. Define r=w-1 for a positive integer block width w. The least feasible full tick is w(2m+1)-((m+1)r-p)/2, where p is specified by the following cases.

For r=2h, p=2 floor(h/(m-1)). For odd r below m-2, p=r+2-m. For odd r at least m-2 and even m, p is the largest positive odd integer at most r/(m-1). For odd r at least m-2 and odd m, p=2 floor((r-(m-2))/(2(m-1))). The numerator (m+1)r-p is nonnegative and even.

A feasible direction is negative on the first axis and positive on all remaining axes, or positive on the first axis and on a nonempty subset of the remaining axes. A fine target coordinate t_i between zero and r gives the negative doubled centered coordinate y_i=r-2t_i. These coordinates lie in the interval from -r to r and have parity r. At each probe, choose the feasible sign giving the smallest dot product with y. The all-positive tail and the single-positive tail directions bound this minimum. At small odd r, if any tail coordinate is negative, choose the positive sign on the first axis and on exactly those negative tail coordinates. An explicit probe with equal tail coordinates attains the maximal minimum for each parity case. Substitute into the exact finite timing criterion.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FamilyFillParity.family_exact_tick`
- Dependency: [D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity](OddBoundaryCapacity.md)
