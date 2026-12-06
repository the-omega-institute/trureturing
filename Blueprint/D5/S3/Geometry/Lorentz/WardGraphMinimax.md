# Minimax recovery from weighted Ward readings

## Abstract

The shortest weighted crossing of the bipartite double cover gives the optimal Ward recovery radius.

**Theorem 1.1 (The shortest odd walk attains the minimax error).**

Lean statement: `D5/S3/Geometry/Lorentz/WardGraphMinimax.weighted_graph_ward_minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/WardGraphMinimax.weighted_graph_ward_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite connected nonbipartite simple graph with nonnegative real edge weights. A reading on an edge differs from the mean of its endpoint residuals by at most its weight. The guarantee permits arbitrary real residual vectors and any transcript satisfying all edge budgets.

The bipartite double cover is connected because the reachable sheets would otherwise color the base graph. Nonnegative weights let closed subwalks be deleted without increasing cost. There are finitely many simple paths, so the minimum cost between the root lifts is attained. The lift swaps preserve cost, and the minimizing crossing projects to a closed odd walk.

Alternating the readouts along that walk guarantees error at most its cost. The signed difference of the two lift distances and its negative both admit the zero transcript and take opposite values at the root. Every estimator therefore has uniform error at least the walk cost. Zero weights are allowed.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/WardGraphMinimax.weighted_graph_ward_minimax`
