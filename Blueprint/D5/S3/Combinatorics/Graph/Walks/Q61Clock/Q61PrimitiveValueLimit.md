# Physical finite-horizon values and their limits

## Abstract

Attained finite-horizon offline maxima and normalized value limits under one-edge connectivity.

Question 6.1 in Tom Meyerovitch and Aidan Young's Rationality and computability of the covering radius for sofic shifts (arXiv:2603.21449v1) concerns exact computation and field membership of the offline value for primitive graphs. The limit argument here supplies an ingredient for the marked compiler family, whose Alice graph has a one-edge connector between every ordered pair of vertices. The decision problem and field membership question require additional arguments. https://arxiv.org/html/2603.21449v1#S4.E6 https://arxiv.org/html/2603.21449v1#S6.Thmlemma1

**Definition 1.1 (Free-start physical payoffs).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.horizonPayoffs`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.horizonPayoffs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an Alice edge graph G, real matrices A on a finite nonempty Bob state set W, and a natural horizon n, take every legal Alice walk of length n with both Alice endpoints free. Its payoff is matrixMinimum A of its edge list, the minimum accumulated weight over Bob walks in the complete graph on W with both Bob endpoints free. The set consists of these real payoffs.

**Theorem 1.2 (Every free-start horizon has a greatest payoff).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_best_horizons`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_best_horizons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose Alice's vertex type is nonempty, its edge type finite, and every ordered pair of Alice vertices has a walk of length one. There exists a sequence best of real numbers such that for every natural n, best(n) is a greatest element of horizonPayoffs G A n. The self-connector supplies walks at all horizons, including the empty walk at zero. Finiteness of the length-n edge lists supplies attainment even when several walks have an identical payoff.

**Theorem 1.3 (A bounded connector defect gives a value limit and finite upper control).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_value_with_upper_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_value_with_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the free-start hypotheses, let C be nonnegative and assume every matrix entry A(e,i,j) has absolute value at most C. There exist a real value v and a sequence best such that best(n) is an attained greatest physical payoff at every natural horizon, best(n)/n tends to v as n tends to infinity, and best(n) ≤ C + (n+1)v for every natural n.

The endpoint score recurrence bounds a length-n payoff between −nC and nC. Concatenate two maximizing legal walks using a single connecting edge. Free-endpoint min-plus payoff is superadditive under word concatenation and that connector costs at least −C, giving best(n)+best(m)−C ≤ best(n+m+1). The shifted sequence u(0)=0, u(n+1)=C−best(n) is subadditive and its normalized terms are bounded below. The subadditive limit theorem gives convergence and the bound through its infimum characterization.

**Theorem 1.4 (A finite real matrix family has a physical value limit).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_isValueLimit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_isValueLimit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With nonempty Alice vertices, finitely many Alice edges, a one-edge connector between every ordered vertex pair, and finite nonempty Bob states, every real matrix family A admits a real value v satisfying IsValueLimit G A v. A finite uniform absolute entry bound exists by taking the supremum of zero together with all absolute entries.

**Definition 1.5 (Physical payoffs with a prescribed Alice start).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.fixedStartHorizonPayoffs`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.fixedStartHorizonPayoffs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each natural n and prescribed Alice vertex s, take the matrixMinimum over the edge list of every legal length-n Alice walk starting at s and ending at any Alice vertex. Bob's two endpoints are free as before.

**Theorem 1.6 (Every prescribed Alice start has the same normalized value).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.fixed_start_value`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.fixed_start_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume finitely many Alice edges, one-edge connectivity, and a real v satisfying IsValueLimit G A v. For each Alice start s there exists a sequence of attained greatest elements of fixedStartHorizonPayoffs G A s n, for every natural n, whose values divided by n tend to v.

A fixed-start maximum is at most the corresponding free-start maximum. A single edge from s to the initial vertex of any free-start maximizing walk prepends a bounded cost and increases its horizon by one. Finiteness supplies a common lower bound on the single-edge payoffs and attainment of every fixed-start maximum. Dividing the upper and lower estimates by the horizon and taking limits gives the same v.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_best_horizons`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_isValueLimit`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.exists_value_with_upper_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.fixedStartHorizonPayoffs`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.fixed_start_value`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit.horizonPayoffs`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability](../Q61ApproximateReturnStability.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState](../Q61ExactMarkedTwoState.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff](../Q61MarkedReturnPayoff.md)
