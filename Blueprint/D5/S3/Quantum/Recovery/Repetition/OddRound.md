# Odd repetition decoding

## Abstract

The finite tensor rotation and minimum-weight recovery give the signed odd-length logical channel.

**Theorem 1.1 (Complementary syndromes and corrected tensor entries).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddRound.complementary_syndrome_recovery`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddRound.complementary_syndrome_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Acknowledgement.* Joseph K. Iverson, John Preskill (2020). *Coherence in logical quantum channels*. DOI: [10.1088/1367-2630/ab8e5c](https://doi.org/10.1088/1367-2630/ab8e5c). URL: <https://arxiv.org/abs/1912.04319>.

*Commentary.*

A word is the set of its one bits. Equal adjacent checks fix every subsequent bit once the first bit is chosen, so each fiber consists of a word and its complement. At odd length exactly one has weight at most r. Its frame sends logical zero to this word and logical one to the complement.

The tensor matrix entry is the product of the local rotation entries, with the off-diagonal entry −i sin(θ/2) at each changed bit. Reading the tensor on the two basis words of the frame gives a_E I + a_{Eᶜ} X.

**Theorem 1.2 (Majority bias and signed coherent coefficient).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddRound.decoded_round_normal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddRound.decoded_round_normal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Acknowledgement.* Joseph K. Iverson, John Preskill (2020). *Coherence in logical quantum channels*. DOI: [10.1088/1367-2630/ab8e5c](https://doi.org/10.1088/1367-2630/ab8e5c). URL: <https://arxiv.org/abs/1912.04319>.

*Commentary.*

At odd length the two mixed products are opposite pure imaginary numbers. The branch Gram matrix is the sum of the two squared amplitudes times the identity. These squares are independent sign weights with site means cos θ_j. Their difference summed over the representatives is the expected majority sign τ.

The coefficient of i[X,ρ] is κ = −(b/2) ∏ sin θ_j, where b = choose(2r,r)/2^(2r). The signed sum comes from grouping the representatives by weight and applying the alternating partial binomial identity. For r = 1 the coefficient is −∏ sin θ_j/4, the sign in the three-site inverse.

The decoded channel identity holds for every complex logical matrix.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddRound.complementary_syndrome_recovery`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddRound.decoded_round_normal`
- Dependency: [D5/S3/Quantum/Recovery/Repetition/InverseCompatibility](InverseCompatibility.md)
