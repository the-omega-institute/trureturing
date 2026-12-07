# Convex entrywise objectives of doubly stochastic matrices

## Abstract

Uniform blocks maximize convex entrywise objectives under a rank cap.

Section 6.4 compares the cubic sums of the balanced two-by-two blocks and the blocks of sizes one and three. The unbalanced partition gives the larger sum. The general optimization can be reduced to finite labelings by combining row support reduction with a convex perspective.

**Definition 1.1 (Fiber size).**

$$\forall (\iota: \operatorname{Type}*) (\kappa: \operatorname{Type}*) [\operatorname{Fintype}\left(\iota\right)] [\operatorname{DecidableEq}\left(\kappa\right)] (c: \iota \to \kappa) (b: \kappa), \operatorname{fiberSize}\left(c, b\right) = \operatorname{card}\left(\left\{i \in \iota \mid c\left(i\right) = b\right\}\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.fiberSize` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cardinality counts all indices assigned to the given label. The index type is finite and equality on the label type is decidable.

**Definition 1.2 (Matrix associated with a labeling).**

$$\forall (\iota: \operatorname{Type}*) (\kappa: \operatorname{Type}*) [\operatorname{Fintype}\left(\iota\right)] [\operatorname{DecidableEq}\left(\kappa\right)] (c: \iota \to \kappa) (i: \iota) (j: \iota), \operatorname{blockMatrix}\left(c\right)\left(i, j\right) = \begin{cases}(\operatorname{fiberSize}\left(c, c\left(i\right)\right): \mathbb{R})^{-1}& c\left(j\right) = c\left(i\right)\\0& c\left(j\right) \ne c\left(i\right)\end{cases}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.blockMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is a real square matrix on the index type. Within each occupied fiber its entries equal the reciprocal of the fiber size. All other entries are zero. Each occupied fiber gives unit row and column sums, and the matrix factors through the label type when that type is finite.

**Definition 1.3 (Entrywise objective from fiber sizes).**

$$\begin{aligned}&\forall (n: \mathbb{N}) (r: \mathbb{N}) (f: \mathbb{R} \to \mathbb{R}) (c: \operatorname{Fin}\left(n\right) \to \operatorname{Fin}\left(r\right)),\\&\quad\operatorname{fiberObjective}\left(f, c\right) = (n: \mathbb{R})^{2} \cdot f\left(0\right) + \sum_{b \in \operatorname{Fin}\left(r\right)} (\operatorname{fiberSize}\left(c, b\right): \mathbb{R})^{2} \cdot (f\left((\operatorname{fiberSize}\left(c, b\right): \mathbb{R})^{-1}\right) - f\left(0\right))\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.fiberObjective` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The baseline counts f(0) for each of the n² entries. An occupied fiber of size s replaces that baseline on a square of s² entries with the value at the reciprocal of s. An empty fiber contributes zero using the real inverse convention at zero.

**Theorem 1.4 (A block maximizer for a convex entrywise objective).**

$$\begin{aligned}&\forall (n: \mathbb{N}) (r: \mathbb{N}), 1 \le r \implies \forall (f: \mathbb{R} \to \mathbb{R}), \operatorname{ConvexOn}\left(\mathbb{R}, [0,1], f\right) \implies\\&\quad\exists (c: \operatorname{Fin}\left(n\right) \to \operatorname{Fin}\left(r\right)), ((\forall (d: \operatorname{Fin}\left(n\right) \to \operatorname{Fin}\left(r\right)), \operatorname{fiberObjective}\left(f, d\right) \le \operatorname{fiberObjective}\left(f, c\right))\\&\quad\land \operatorname{blockMatrix}\left(c\right) \in \operatorname{doublyStochastic}\left(\mathbb{R}, \operatorname{Fin}\left(n\right)\right)\\&\quad\land \operatorname{rank}\left(\operatorname{blockMatrix}\left(c\right)\right) \le r\\&\quad\land \sum_{i \in \operatorname{Fin}\left(n\right)} \sum_{j \in \operatorname{Fin}\left(n\right)} f\left(\operatorname{blockMatrix}\left(c\right)\left(i, j\right)\right) = \operatorname{fiberObjective}\left(f, c\right)\\&\quad\land (\forall (A: \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), \mathbb{R}\right)), A \in \operatorname{doublyStochastic}\left(\mathbb{R}, \operatorname{Fin}\left(n\right)\right) \implies \operatorname{rank}\left(A\right) \le r \implies \sum_{i \in \operatorname{Fin}\left(n\right)} \sum_{j \in \operatorname{Fin}\left(n\right)} f\left(A\left(i, j\right)\right) \le \operatorname{fiberObjective}\left(f, c\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_convex_entrywise_maximizer` (`✓ std3`). ∎

*Resolves.* `Problems/lavi-2026-convex-entrywise-optimization` (proved) by `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_convex_entrywise_maximizer` and `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_power_sum_eq` and `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.power_sum_le`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lavi-2026-convex-entrywise-optimization","declaration_gid":"D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_convex_entrywise_maximizer","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lavi-2026-convex-entrywise-optimization","declaration_gid":"D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_power_sum_eq","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lavi-2026-convex-entrywise-optimization","declaration_gid":"D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.power_sum_le","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yair Lavi (2026). *Vector Packing and Sharp Bounds for Matrices of Bounded Rank*. DOI: [10.48550/arXiv.2612.02539](https://doi.org/10.48550/arXiv.2612.02539). URL: <https://arxiv.org/abs/2612.02539v1>.

*Commentary.*

Start with all row weights equal to one and sum the centered values of f in each row, subtracting f(0) for every entry. If the positive support exceeds the matrix rank, its rows are linearly dependent. Unit row sums force the dependence coefficients to sum to zero, so a nonzero dependence has both signs. Orient it to give a nonnegative change in the weighted score, then move along it until a weight reaches zero. Each move preserves the weighted column sums. Repetition leaves at most rank(A) positive weights.

Scale the surviving rows by those weights. Every column still sums to one. For a nonnegative row of mass m, its centered perspective is m times the sum of f at the entries divided by m, each centered by subtracting f(0). The zero row contributes zero. The perspective is convex because mixing two rows mixes their normalized entries with weights proportional to the two scaled masses. Its sum over the surviving rows equals the weighted score.

The scaled matrix belongs to a product of column simplexes. It is a convex combination of matrices with one unit entry per column. Convexity gives one such assignment whose summed perspective is at least that of the scaled matrix. A row assigned s columns has mass s and s normalized entries equal to 1/s when s is positive. Its perspective equals the centered contribution of the corresponding square block, with zero contribution for an empty row.

Inject the surviving row indices into Fin r and label each original index by its assigned row. Restoring the baseline yields a block objective at least as large as the original objective. The labeling set is finite and nonempty for r at least one, so a maximum among these labelings gives a single feasible maximizer for all matrices.

**Theorem 1.5 (Upper bound for real entrywise powers).**

$$\begin{aligned}&\forall (n: \mathbb{N}) (r: \mathbb{N}) (p: \mathbb{R}), r \le n \implies 2 \le p \implies\\&\quad\forall (A: \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), \mathbb{R}\right)), A \in \operatorname{doublyStochastic}\left(\mathbb{R}, \operatorname{Fin}\left(n\right)\right) \implies \operatorname{rank}\left(A\right) \le r \implies\\&\quad\sum_{i \in \operatorname{Fin}\left(n\right)} \sum_{j \in \operatorname{Fin}\left(n\right)} A\left(i, j\right)^{p} \le (r: \mathbb{R}) - 1 + ((n: \mathbb{R}) - (r: \mathbb{R}) + 1)^{2 - p}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.power_sum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Lavi (2026). *Vector Packing and Sharp Bounds for Matrices of Bounded Rank*. DOI: [10.48550/arXiv.2612.02539](https://doi.org/10.48550/arXiv.2612.02539). URL: <https://arxiv.org/abs/2612.02539v1>.

*Commentary.*

For the real power p at least two, each occupied fiber of size s contributes s raised to 2−p. For two positive sizes a and b, replacing them by one and a+b−1 weakly increases their combined contribution. Iterating concentrates the excess above one in a single fiber. If the number of occupied fibers is below r, replacing that count by r weakly increases the resulting bound because the exponent 2−p is nonpositive.

**Theorem 1.6 (The exact power sum of the block matrix).**

$$\begin{aligned}&\forall (n: \mathbb{N}) (r: \mathbb{N}) (p: \mathbb{R}), 1 \le r \implies r \le n \implies (p \ne 0 \lor r = 1) \implies\\&\quad\exists (c: \operatorname{Fin}\left(n\right) \to \operatorname{Fin}\left(r\right)) (\ell: \operatorname{Fin}\left(r\right)), (\operatorname{fiberSize}\left(c, \ell\right) = n - r + 1\\&\quad\land (\forall (b: \operatorname{Fin}\left(r\right)), b \ne \ell \implies \operatorname{fiberSize}\left(c, b\right) = 1)\\&\quad\land \operatorname{blockMatrix}\left(c\right) \in \operatorname{doublyStochastic}\left(\mathbb{R}, \operatorname{Fin}\left(n\right)\right)\\&\quad\land \operatorname{rank}\left(\operatorname{blockMatrix}\left(c\right)\right) \le r\\&\quad\land \sum_{i \in \operatorname{Fin}\left(n\right)} \sum_{j \in \operatorname{Fin}\left(n\right)} \operatorname{blockMatrix}\left(c\right)\left(i, j\right)^{p} = (r: \mathbb{R}) - 1 + ((n: \mathbb{R}) - (r: \mathbb{R}) + 1)^{2 - p})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_power_sum_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Lavi (2026). *Vector Packing and Sharp Bounds for Matrices of Bounded Rank*. DOI: [10.48550/arXiv.2612.02539](https://doi.org/10.48550/arXiv.2612.02539). URL: <https://arxiv.org/abs/2612.02539v1>.

*Commentary.*

Choose one fiber with the natural-number size n−r+1 and give every other label a singleton fiber. This uses exactly n indices when 1 ≤ r ≤ n. For p ≠ 0, the off-block entries contribute zero, each singleton contributes one, and the large block contributes its size raised to 2−p.

For p = 0, every real entry contributes one, including zero entries, so the sum is n². The stated expression also equals n² when r = 1. When r > 1 the expression counts the entries within the blocks, and at least one entry lies off the blocks, so it is strictly smaller than the sum. For p ≥ 2, the upper bound above makes the block sum a global maximum.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.blockMatrix`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_convex_entrywise_maximizer`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_power_sum_eq`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.fiberObjective`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.fiberSize`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.power_sum_le`
