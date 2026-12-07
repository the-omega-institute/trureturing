# Inverse compatibility for three-qubit repetition

## Abstract

The three labelled syndrome moments determine the exact set of compatible signed logical parameters.

**Theorem 1.1 (Exact joint inverse for biases and signed sines).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/InverseCompatibility.compatible_iff_inverseCases`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/InverseCompatibility.compatible_iff_inverseCases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

Write mᵢⱼ = xᵢxⱼ for labelled pair moments, with 0 ≤ xᵢ ≤ 1. The logical bias is τ = (x₁ + x₂ + x₃ − x₁x₂x₃)/2. The signed coherence satisfies 4κ = −y₁y₂y₃ with yᵢ² = 1 − xᵢ².

If all three moments are positive, the unique biases are xᵢ = √(mᵢⱼmᵢₖ/mⱼₖ). Each must be at most one. Their bias formula fixes τ and 16κ² = (1 − x₁²)(1 − x₂²)(1 − x₃²).

If exactly one moment a is positive, it must be at most one. The third bias vanishes, and the other two are roots τ ± √(τ² − a). The roots are real and lie in [0,1] exactly when √a ≤ τ ≤ (1 + a)/2. The exact joint condition is 16κ² + 4τ² = (1 + a)². The same interval and equation with a = 0 cover all three zero moments. Negative moments and exactly two positive moments with the third zero are infeasible.

For any admitted pair (τ,κ), use the reconstructed biases and square roots of 1 − xᵢ² for the sine magnitudes. Choosing the sign of one sine realizes the required product. If any magnitude vanishes, κ is zero.

**Theorem 1.2 (Joint attainment by one ideal repetition-code round).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/InverseCompatibility.decoded_round_iff_inverseCases`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/InverseCompatibility.decoded_round_iff_inverseCases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Acknowledgement.* Joseph K. Iverson, John Preskill (2020). *Coherence in logical quantum channels*. DOI: [10.1088/1367-2630/ab8e5c](https://doi.org/10.1088/1367-2630/ab8e5c). URL: <https://arxiv.org/abs/1912.04319>.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

Each independent site rotation uses exp(−iθᵢX/2) with −π/2 ≤ θᵢ ≤ π/2. The codewords in each orthogonal syndrome pair differ by the all-qubit flip. Minimum-weight recovery therefore gives aᵣI + bᵣX on the logical qubit. The orthogonal syndrome decoder removes cross-syndrome blocks.

The product bᵣ conjugate(aᵣ) is i times the product of all half-angle cosines and sines at weight zero and −i times that product at each weight one. This gives the unconditional term iκ[X,ρ] with κ = −sin(θ₁)sin(θ₂)sin(θ₃)/4. The identity and flip weights are (1 + τ)/2 and (1 − τ)/2.

The syndrome weights are the sums of the two squared amplitudes. Their labelled parity moments are the products of the corresponding cosines. Taking θᵢ = ± arccos(xᵢ), with the signs chosen from the signed sines, attains the three moments and the unconditional channel in the same round.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/InverseCompatibility.compatible_iff_inverseCases`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/InverseCompatibility.decoded_round_iff_inverseCases`
- Dependency: [D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding](../OrthogonalSyndromeDecoding.md)
