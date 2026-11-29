# Breadth-first site estimates

## Abstract

For a connected finite chordal graph, assume the predecessor weights agree within each nonroot cohort and satisfy the specified cohort-mass identity. If the path counters are bounded by B, the reconstruction cap is 4 − 1/(1+2B).

**Theorem 1.1 (The connected weighted potential).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/BreadthFirstSites.exists_connected_cohort_potential`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/BreadthFirstSites.exists_connected_cohort_potential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each breadth-first site uses the shadow anchor, one predecessor, and the edge to the current vertex. Two triangle curls bound the site diameter. Comparing a shared predecessor gives the horizontal estimate, and matching all sites gives the one-cohort estimate.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/BreadthFirstSites.exists_connected_cohort_potential`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/Perturbation](Perturbation.md)
