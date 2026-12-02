# Perturbation of a breadth-first potential

## Abstract

Suppose the initial residual cap is four, the horizontal cap is three, and the weighted transported predecessor average lies within distance two of the initial potential. The selected representative of each predecessor cohort carries the prescribed mass and gives a residual at most two.

**Theorem 1.1 (The uniform perturbation estimate).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/Perturbation.exists_perturbed_potential`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/Perturbation.exists_perturbed_potential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Move each potential toward the transported average by its path counter divided by twice 1+2B. The selected predecessor weight gives a credit that pays for the earlier endpoint’s shift plus the reciprocal gap.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/Perturbation.exists_perturbed_potential`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/WeightedTwoStepBFS](../WeightedTwoStepBFS.md)
