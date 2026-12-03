# Fibers of graph observations

## Abstract

Edge differences, pinned vertex values, and a total sum give an exact description of the ambiguity in a vertex function.

**Theorem 1.1 (The component constants).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber.observation_fiber_iff_existsUnique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber.observation_fiber_iff_existsUnique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two functions with the same edge differences differ by a unique constant on each connected component. Equal pinned values make the constant zero on each component meeting the pin set. The total-sum condition imposes one relation, with each constant weighted by the number of vertices in its component. A component of size divisible by the characteristic has weight zero.

For the five core axes in the signed Q9 reduction, changes to upper coefficients on a core pair are signed multiples of the difference between two core potentials. Observing one such coefficient fixes an edge difference. Observing a coefficient on one core axis and all four outside axes pins a vertex value. The theorem applies after this exterior-algebra representation is established.

**Theorem 1.2 (Reconstruction on a connected graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber.eq_of_connected_edge_differences_and_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber.eq_of_connected_edge_differences_and_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the vertex count is nonzero in the coefficient field, observations on a connected graph and the total sum determine the vertex function. For the five core axes over the field of order three, a spanning tree of observed pair differences suffices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber.eq_of_connected_edge_differences_and_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber.observation_fiber_iff_existsUnique`
