# Odd-Radius Class-Boundary Probes

## Abstract

A threshold family with two inclusion-minimal winning sets admits exact odd-radius scores for the full grid and for single class boundaries.

**Theorem 1.1 (Exact odd-radius scores for two minimal winning sets).**

$$\begin{aligned}\forall d, k, L, R, D, h, e, A, B,\\\operatorname{TwoMinimal}\left(A, B\right) \Rightarrow\\k < D \land \operatorname{Reachable}\left(D\right) \land p = 1 \land \operatorname{P}\left(r\right) = K-\operatorname{max}\left(q-r, \operatorname{mod}\left(q-1, 2\right)\right)\\\land V = K-\operatorname{min}\left(q-1, \lvert q-r \rvert\right)\\\land (\forall a, t, \operatorname{Cut}\left(a, t\right) \Rightarrow \operatorname{M}\left(t\right) \le V)\\\land (\exists a, t, \operatorname{Cut}\left(a, t\right) \land \operatorname{M}\left(t\right) = V)\\\land (V = \operatorname{P}\left(r\right) \Leftrightarrow q \le 2 \lor r \le q+\operatorname{mod}\left(q-1, 2\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OddClassBoundaryFill.odd_rectangle_cutoffs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a wall-free rectangle with natural margins L and R, k bilateral axes, and prescribed nearest distance D. Let e be any numbering of the bilateral axes and h a natural number. The odd radius r is 2h+1. Write w(i) for the absolute margin gap on axis e(i) and H for twice D minus the base capacity. The threshold condition says that a numbered positive set S satisfies twice its gap sum minus the total gap sum at least H exactly when it contains A or B. TwoMinimal means this condition holds for every S, with A and B incomparable by inclusion and the exclusive size of A at most the exclusive size of B. The displayed premises use A not contained in B and the size comparison, which imply the other noncontainment.

Let p and q be the exclusive sizes of A and B. Write c for the size of their intersection and z for the number of axes outside their union. Set K equal to cr minus z. The full-grid value P is the maximum, over original probes at radius r, of the minimum feasible-sign dot product M(t). Cut(a,t) means that a is an integer threshold and t is an original probe whose aligned coordinate on each axis is r if its gap is at least a and one otherwise. A cutoff retains equal-gap axes together. The quantified upper bound and equality witness give the cutoff optimum V.

The threshold admits the positive set A, giving reachability. Its empty positive set is infeasible. On the smaller-margin orientation each bilateral axis contributes at least one, so the prescribed distance D exceeds k. A one-axis exchange between exclusive sets would give opposite strict weight comparisons if both exclusive sets had at least two axes. It follows that the smaller is a singleton. The analogous exchanges place the common block strictly above the other axes and the excluded block strictly below them. If q is at least two, the singleton is strictly heavier than every member of the larger exclusive block.

The existing ordered-probe result supplies a nonnegative maximizer on the full grid. There, the minimum score over feasible signs is the smaller score of A and B. This is the common coordinate sum minus the excluded sum and the absolute difference of the two exclusive sums. The bounds on each sum and the parity of an odd-coordinate sum give the full-grid penalty. A maximizing probe puts common axes at r, excluded axes and the larger exclusive block at one, and the singleton at the largest odd level at most both r and q. The proof lifts these coordinates to actual grid indices.

For a cutoff, the exclusive imbalance is at least q minus one if both exclusive blocks stay at one, or if any larger-block axis joins the singleton at r. Raising only the singleton gives the other possible minimizing penalty, the absolute value of q minus r. Strict block separation makes both minimizing patterns legal whenever needed. For q equal to one, the cutoff after the common block already attains zero penalty. Comparing the two attained formulas gives the stated threshold.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/OddClassBoundaryFill.odd_rectangle_cutoffs`
- Dependency: [D5/S3/Combinatorics/Polycubes/FillTimePeriodicity](FillTimePeriodicity.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/OrderedFillProbe](OrderedFillProbe.md)
