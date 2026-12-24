# Odd Boundary Capacity for Cooperative Fill Time

## Abstract

Exact full-target timing reduces to feasible directions on a finite probe grid.

**Theorem 1.1 (Exact feasible timing at arbitrary positive widths).**

$$\begin{aligned}0 < w \land \operatorname{BilateralCount}\left(L, R\right) \le D \Rightarrow (\operatorname{AttainableBy}\left(L, R, w, D, n\right) \Leftrightarrow \\\forall t \in \operatorname{FineGrid}\left(L, w\right), \exists s, \operatorname{Feasible}\left(L, R, D, s\right) \land wD \le n + \operatorname{BilateralSaving}\left(L, R, s, t\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.timing_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a wall-free rectangular box of positive block width w, with k bilateral axes and nearest coarse source distance D at least k, some admissible whole-source-block configuration fills the target by tick n precisely when each fine probe has a feasible sign direction with total bilateral saving plus n at least wD. A direction is feasible when its selected bilateral margins plus all unilateral capacities total at least D. Its saving on a bilateral axis is the fine coordinate for a positive sign and w-1 minus that coordinate for a negative sign.

To prove necessity, take the outward endpoints on all unilateral coordinates and apply the source distance formula to a source reaching the resulting probe. Its sign choices, arbitrarily extended at zero displacement, supply the inequality and a capacity at least D. For sufficiency, the support-constrained allocation in BoundaryCapacity gives a source of distance exactly D active on every bilateral axis with the desired signs. All in-box sources at that distance provide a single nonempty source family that works for every probe. This criterion also yields the optimum when the universal lower bound cannot be attained.

**Theorem 1.2 (Exact finite-probe criterion).**

$$\begin{aligned}\operatorname{BilateralCount}\left(L, R\right) \le D \Rightarrow (\operatorname{AttainsOdd}\left(L, R, D, h\right) \Leftrightarrow \forall t \in \operatorname{FineGrid}\left(L, 2h + 1\right), \exists s, \\\operatorname{Feasible}\left(L, R, D, s\right) \land \operatorname{Covers}\left(L, R, h, s, t\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.probe_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the wall-free rectangular box, full source blocks and synchronous closed face-neighbor propagation. Let L and R be the margins, k the number of bilateral axes, D the nearest coarse source distance, and w=2h+1. Assume k is at most D. Attainment means some admissible source set first fills the target exactly at the lower threshold wD-kh. For a sign direction, sum the allowed margin on each bilateral axis and the available margin on each other axis. The direction is feasible if that sum is at least D. FineGrid(L,w) is the target grid in the ambient dimension of L, with coordinates from zero through w-1. The direction covers it if the sum of directional savings on bilateral axes is at least kh, using t in the positive direction and 2h-t in the negative direction.

For necessity, move the probe to the outward endpoints on one-sided axes. A source reaching that point by the threshold has magnitude sum at least D. Extend its signs on inactive axes to obtain a feasible direction whose savings sum is at least kh. For sufficiency, require a unit of source magnitude on each bilateral axis and use the frozen bounded allocation to distribute the remaining D-k units. For each covered probe the corresponding shell source reaches it by the threshold. Use the complete in-box shell at distance D as a single source set for all probes and apply the lower bound.

**Theorem 1.3 (Complementary directions and the resolution at which they are necessary).**

$$\begin{aligned}\operatorname{BilateralCount}\left(L, R\right) \le D \Rightarrow ((\operatorname{Complementary}\left(L, R, D\right) \Rightarrow \operatorname{AttainsOdd}\left(L, R, D, h\right)) \land\\(\operatorname{MarginImbalanceAtMost}\left(L, R, h\right) \Rightarrow \operatorname{AttainsOdd}\left(L, R, D, h\right) \Rightarrow \operatorname{Complementary}\left(L, R, D\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.complementary_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complementary pair consists of a feasible direction and its sign reversal. Their sums of bilateral savings add to 2kh at every probe, so one covers each probe. For necessity, suppose every bilateral axis has absolute margin imbalance at most h. Choose the probe at h+L-R along the bilateral axes. A feasible direction covering this probe has capacity no greater than its reversal. Its reversal is therefore feasible too.

**Theorem 1.4 (A family with an exact half-width transition).**

$$3 \le m \Rightarrow ((\operatorname{FamilyAttains}\left(m, h\right) \Leftrightarrow h < m - 1) \land \neg \operatorname{FamilyComplementary}\left(m\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.family_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m at least three, use m+1 bilateral axes with L all one, R=(m,2,...,2), and D=2m+1. The capacities of a direction and its reversal sum to 4m+1, below 2D, so a complementary feasible pair never exists. The resolution condition rules out attaining the bound when h is at least m-1.

For smaller h, use the direction that is positive on all m light axes and negative on the first axis, as well as the m directions that are positive on the first axis and exactly one light axis. All are feasible. If a probe is missed by these m+1 directions, let b be the negative centered probe and H the sum of its light coordinates. The strict integer inequalities give H-b0 at least one and b0+2bj-H at least one for every light index j. Sum the latter inequalities and combine the result with H-b0 at least one to obtain b0 at least m-1, impossible when h is smaller.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.complementary_criterion`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.family_attainment`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.probe_criterion`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity.timing_criterion`
- Dependency: [D5/S3/Combinatorics/Polycubes/BoundaryCapacity](BoundaryCapacity.md)
