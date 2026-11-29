# Soundness of the finite obstruction check

## Abstract

Soundness of the finite obstruction check

**Theorem 1.1 (check_core_sound).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.check_core_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.check_core_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

A core whose inverse data and all maximal extension obstructions pass the checker cannot admit a weight model.

**Theorem 1.2 (maximal_extension_sound).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.maximal_extension_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.maximal_extension_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

A passing extension list contains the mandatory types, has no duplicates, is pairwise compatible and is maximal by inclusion of types. Any compatible list containing all its types contributes no new type.

**Theorem 1.3 (inverse_check_sound).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.inverse_check_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.inverse_check_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

The checked integer matrix product and positive denominator identify the inverse of the real core as the scaled certificate numerator.

## References

- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.check_core_sound`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.inverse_check_sound`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker.maximal_extension_sound`
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/ExtensionCoverage](ExtensionCoverage.md)
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage](OrbitCoverage.md)
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/Separator](Separator.md)
