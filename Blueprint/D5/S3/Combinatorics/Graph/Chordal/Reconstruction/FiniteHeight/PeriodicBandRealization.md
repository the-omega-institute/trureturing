# Finite realization of the weighted periodic rows

## Abstract

For positive integers w and q with w(q+1) at most h, every threshold below the weighted periodic trace ratio is strictly exceeded by a finite chordal gain in a real finite-dimensional Banach space. The rolling prefix tree gives a clique-tree height at most h.

**Theorem 1.1 (Finite-dimensional strict witnesses).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandRealization.exists_height_weighted_periodic_band`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandRealization.exists_height_weighted_periodic_band` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed order cochain for a light initial row has unit edge and curl budgets after scaling and subtracting an age gradient. The gradient vanishes on residual chains. Localization controls the marked-vertex errors and the summed row inequalities force the trace bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandRealization.exists_height_weighted_periodic_band`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/ChordalBanachSharpFour](../../ChordalBanachSharpFour.md)
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/CliqueTreeBanachPotential](../../CliqueTreeBanachPotential.md)
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/EliminationForest](../../EliminationForest.md)
