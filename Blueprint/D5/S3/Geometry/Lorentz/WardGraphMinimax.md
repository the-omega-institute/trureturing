# Minimax recovery from indexed Ward readings

## Abstract

The endpoint graph determines the optimal root recovery error from finite indexed Ward readings.

**Theorem 1.1 (The shortest odd walk attains the minimax error).**

Lean statement: `D5/S3/Geometry/Lorentz/WardGraphMinimax.indexed_ward_minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/WardGraphMinimax.indexed_ward_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a finite vertex type and a finite index type of observations, each with two distinct endpoints and a nonnegative real error budget. An observation differs from the mean of the endpoint residuals by at most its budget. Parallel and reversed observations are allowed, and the guarantee quantifies over arbitrary real residuals and compatible transcripts.

Selecting the minimum-budget observation in each unordered endpoint pair preserves the attainable risks. Conversely, repeating a compatible compressed observation across its original indices meets each original budget.

If the endpoint graph is connected and nonbipartite, a minimizing walk between the two root lifts is attained in the weighted bipartite double cover. Projecting it gives an odd closed walk whose alternating estimator attains the minimum uniform error. The distance difference on the two sheets gives opposite root residuals fitting the same transcript. Zero budgets are allowed.

**Theorem 1.2 (A bipartite endpoint graph has no finite uniform guarantee).**

Lean statement: `D5/S3/Geometry/Lorentz/WardGraphMinimax.indexed_ward_bipartite_risks_eq_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/WardGraphMinimax.indexed_ward_bipartite_risks_eq_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A two-coloring assigns opposite residuals at the endpoints of each reading. The magnitude of this alternating residual can be arbitrarily large at the chosen root while all observations remain zero. The same transcript is compatible with its negative.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/WardGraphMinimax.indexed_ward_bipartite_risks_eq_empty`
- Truth anchor: `D5/S3/Geometry/Lorentz/WardGraphMinimax.indexed_ward_minimax`
