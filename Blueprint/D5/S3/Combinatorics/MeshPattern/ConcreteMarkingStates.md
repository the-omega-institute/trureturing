# Concrete marking states for separable mesh patterns

## Abstract

Concrete marking states for separable mesh patterns.

**Theorem 1.1 (Size of the state set).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.card_Q`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.card_Q` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

There are 1041 formal states. Degree zero contributes one, degree one contributes 2 to the fourth power, and degree two contributes two orders times 2 to the ninth power.

**Theorem 1.2 (Degrees, order and occupied cells).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.transition_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.transition_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

When two states carry a total of at most two marks, their transition yields a state with the summed degree, the joined order and the translated union of occupied cells for the chosen sign.

**Theorem 1.3 (Transition realizes joined markings).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.transition_join`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.transition_join` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For both signs and any pair of nonempty permutations, the state of joined admissible markings is exactly the transition of the states of the two child markings.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.card_Q`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.transition_exact`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.transition_join`
- Dependency: [D5/S3/Combinatorics/MeshPattern/MeshPartialMarks](MeshPartialMarks.md)
- Dependency: [D5/S3/Combinatorics/MeshPattern/SeparableHistogram](SeparableHistogram.md)
