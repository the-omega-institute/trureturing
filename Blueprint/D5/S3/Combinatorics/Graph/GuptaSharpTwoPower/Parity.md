# Boolean step sets on the parity classes

## Abstract

Boolean step sets on the parity classes.

**Definition 1.1 (Parity of a half-index).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.indexParity`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.indexParity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Reduce the half-index modulo two.

**Definition 1.2 (Step-set indicator).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.stepIndicator`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.stepIndicator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The rational indicator is one on the finite step set and zero elsewhere.

**Definition 1.3 (Parity step sets).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.ParityStepSets`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.ParityStepSets` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Each same-parity block uses a symmetric difference step set that excludes zero. Either step set may be empty. The cross block uses difference and sum step sets whose occupied parities are disjoint, and the reverse cross block is its transpose.

**Theorem 1.4 (Boolean parity decomposition).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.exists_parity_step_sets`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.exists_parity_step_sets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The sum and difference of the two half-indices run through all pairs of equal parity. If one kernel varies on a parity, the Boolean condition forces the other to be constant on that parity. Absorbing the constant gives the indicated step sets.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.ParityStepSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.exists_parity_step_sets`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.indexParity`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity.stepIndicator`
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Blocks](Blocks.md)
