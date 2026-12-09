# Decorated permutations and Thawinrak's Problem 6.4

## Abstract

A decorated permutation statistic counts the factorial-scaled magic coefficients of three families of Minkowski sums.

**Theorem 1.1 (The magic coefficients in the three families).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.problem64_source_instances`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.problem64_source_instances` (`✓ std3`). ∎

*Resolves.* `Problems/thawinrak-2026-problem-64` (proved) by `D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.problem64_source_instances`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"thawinrak-2026-problem-64","declaration_gid":"D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.problem64_source_instances","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Warut Thawinrak (2026). *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*. DOI: [10.48550/arXiv.2612.13314](https://doi.org/10.48550/arXiv.2612.13314). URL: <https://arxiv.org/abs/2612.13314v1>.

*Commentary.*

Let n be any nonnegative integer. In the principal-filter family, take any reflexive and transitive relation on the n coordinates and sum the trimmed simplices of its principal upper sets, each with weight one. In the preorder-filter family add the trimmed simplex of every nonempty upper set, with an arbitrary nonnegative integral weight for each set. In the cube-augmented family add the closed unit cube to the weighted Minkowski sum of the auxiliary trimmed simplices. Each label in an arbitrary finite set of left labels supplies a neighborhood and a nonnegative integral weight. A trimmed simplex is the convex hull of zero and the coordinate unit vectors in its neighborhood.

For each of these sums Q there exist rational polynomials E and p with p of degree at most n such that E(t) counts the integer points of the actual scalar dilate tQ for every nonnegative integer t, and E(t) is the sum of p.coeff(i) times t to the power i times (1+t) to the power n-i over i from zero to n. For every pair E and p satisfying those properties, and every nonnegative integer i, n! times p.coeff(i) is the cardinality of the decorated permutations whose statistic equals i.

Choose a support H of active principal labels and a bounded demand vector on those labels and all auxiliary labels, with positive demands on the active principal labels. For every subset of these labels, the sum of its demands is at most the number of coordinates in the union of its neighborhoods outside H. Include H empty with all feasible auxiliary demands, as in the corrected sum for Equation (50). Partition the n letters into labeled blocks, of size one more than each active principal demand and of size equal to each auxiliary demand, together with the block of unused letters. A global permutation preserves the blocks. In each active principal block the least letter must lie in a two-cycle. Its image under the permutation determines its partner, and the two-cycle contributes one. Each other cycle of length s in that block independently chooses an exponent from zero through s. Each cycle of length s in an auxiliary block independently chooses one of the colors indexed by that label's weight and an exponent from one through s. Fixed points are individually indexed cycles of length one. The unused letters may permute freely within their block. Their cycles carry no choices and contribute zero. The statistic adds the contributions of the distinguished two-cycles and the chosen exponents.

The lattice-point count is reduced to the capacity inequalities by integer allocations in the summands. The weighted Hall count follows by cloning labels and counting multiset allocations. The squarefree count uses the equivalence between Hall demands and rooted transportation trees, the signed root paths and positive margin flows, and grouping the cloned labels by their original label. The resulting rising and squarefree binomial identities permit polynomial regrouping. The cycle factors count the decorations, and the sum of their monomials extracts the desired statistic fibers. Polynomial uniqueness on natural dilations and injectivity of the magic basis make the interpretation independent of the choice of E and p.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.problem64_source_instances`
