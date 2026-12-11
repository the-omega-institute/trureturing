# Frobenius distance at eigenvalue five

## Abstract

The attained Frobenius distance from an anchored five-by-five Gram to the sharp purity orbit.

**Theorem 1.1 (Exact raw distance to a sharp purity maximizer).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_maximizer_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_maximizer_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite-output real coefficient factor G with five-dimensional inputs. Assume that G preserves the product of squared norms on all real product vectors and that its Gram R has a unit eigenvector of eigenvalue five. Let L be the sum of the five largest eigenvalues of R counted with multiplicity. Over the normalized real flat purity maximizers B, the squared Frobenius distance from R to 25B attains its minimum at (2/3)(19 − L)².

The characteristic polynomial gives the ordered spectrum and the lower bound follows from the trace inequality. In aligned product coordinates the Gram and a sharp reference share a common matrix term. A proper rotation arranges their alternating four-forms on the same ray when the input form is nonzero. The common term cancels, giving an attaining matrix.

**Theorem 1.2 (Exact normalized distance to the maximizing class).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_normalized_maximizer_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_normalized_maximizer_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same hypotheses, the squared Frobenius distance from R/25 to the normalized flat purity maximizing class attains its minimum at 2(19 − L)²/1875.

**Theorem 1.3 (Exact normalized distance to the product rotation orbit).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_normalized_productOrbit_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_normalized_productOrbit_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any normalized real flat purity maximizer C. Its orbit under independent determinant-one orthogonal changes of the two five-dimensional factors is the maximizing class. The squared Frobenius distance from R/25 to that orbit attains its minimum at 2(19 − L)²/1875.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_maximizer_distance`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_normalized_maximizer_distance`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_normalized_productOrbit_distance`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveCharpoly](AnchoredFiveByFiveCharpoly.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/FiveByFiveMaximizerOrbit](FiveByFiveMaximizerOrbit.md)
