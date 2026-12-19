# Logical information in the repetition syndrome

## Abstract

Adjacent parity measurements after coherent repetition rotations distinguish logical inputs only at even length.

**Theorem 1.1 (Odd-length syndrome law).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Commentary.*

A joint parity projector selects two complementary basis words. Restrict the rotated encoding to those two rows and expand the trace against the input. The two squared amplitudes give the product-Bernoulli pushforward. At odd length the complementary product is purely imaginary, so its real part vanishes and the mass is independent of the logical input.

**Theorem 1.2 (Even-length syndrome law).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_even`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Commentary.*

At even length the complementary product has real phase (−1)^(n/2) times the parity of the flip subset. Multiplying the measured signs over disjoint adjacent pairs gives that subset parity. The resulting signed interference is proportional to the logical Pauli X expectation and the product of the sines of the rotation angles.

**Theorem 1.3 (Total variation of the even-length syndrome).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_even_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_even_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Commentary.*

Subtract the laws at the same angles. All outcomes have the same absolute difference. Summing over the 2^(n−1) choices of adjacent check bits cancels the power of two in the pointwise coefficient.

**Theorem 1.4 (A single measured sign preserves total variation).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.chi_preserves_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.chi_preserves_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Commentary.*

At even length each sign class has a common signed mass difference, so summing within each class before taking absolute values keeps the full distance. At odd length both input laws agree at each outcome.

**Theorem 1.5 (Distance between opposite logical X eigenstates).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.x_eigenstates_even_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.x_eigenstates_even_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Commentary.*

The two normalized eigenprojectors have Pauli X expectations +1 and −1. Substitution gives the absolute product of the sines of the rotation angles.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_even`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_even_tv`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.born_law_odd`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.chi_preserves_tv`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/SyndromeContrast.x_eigenstates_even_tv`
- Dependency: [D5/S3/Quantum/Recovery/Repetition/OddRound](OddRound.md)
