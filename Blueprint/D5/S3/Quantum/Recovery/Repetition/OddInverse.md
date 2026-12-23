# Odd repetition syndrome-to-channel inverse

## Abstract

For n = 2r+1 ≥ 3, apply independent local rotations exp(−iθⱼX/2) with θⱼ ∈ [−π/2,π/2], then measure adjacent parities and correct the minimum-weight representative. Put b = choose(2r,r)/2^(2r).

**Theorem 1.1 (Reconstruction from a positive triangle).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddInverse.positive_triangle_channel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddInverse.positive_triangle_channel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Acknowledgement.* Joseph K. Iverson, John Preskill (2020). *Coherence in logical quantum channels*. DOI: [10.1088/1367-2630/ab8e5c](https://doi.org/10.1088/1367-2630/ab8e5c). URL: <https://arxiv.org/abs/1912.04319>.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

Fix a positive triangle i,j,k. Set xᵢ = √(mᵢⱼmᵢₖ/mⱼₖ) and xₗ = mᵢₗ/xᵢ for l ≠ i. Every xₗ must lie in [0,1] and every distinct product must match its labelled observation, including zeros. The majority expectation fixes τ. Choosing either sign at one site realizes κ = ±(b/2) ∏ √(1 − xⱼ²), with one value when the product vanishes.

**Theorem 1.2 (Exact sparse compatibility arc).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddInverse.sparse_channel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddInverse.sparse_channel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Acknowledgement.* Joseph K. Iverson, John Preskill (2020). *Coherence in logical quantum channels*. DOI: [10.1088/1367-2630/ab8e5c](https://doi.org/10.1088/1367-2630/ab8e5c). URL: <https://arxiv.org/abs/1912.04319>.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

Suppose every off-diagonal moment is zero except one unordered pair with value a in both orientations. The exact conditions are 0 ≤ a ≤ 1, 2b√a ≤ τ ≤ b(1+a), and τ² + 4κ² = b²(1+a)². The same conditions at a = 0 apply to all-zero pair data.

With at most two biased sites the difference between complementary masses keeps only linear terms. For either site the signed count of the low-weight representatives telescopes to choose(2r,r), giving τ = b(u+v). Dividing both odd-length channel coordinates by 2b gives the three-site singular fiber. The two biases are the roots of z² − (τ/b)z + a, and either coherent sign is attained.

**Theorem 1.3 (Joint attainment with a full syndrome law).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddInverse.syndrome_channel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddInverse.syndrome_channel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Acknowledgement.* Joseph K. Iverson, John Preskill (2020). *Coherence in logical quantum channels*. DOI: [10.1088/1367-2630/ab8e5c](https://doi.org/10.1088/1367-2630/ab8e5c). URL: <https://arxiv.org/abs/1912.04319>.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

The full law and the unconditional map ρ ↦ (1+τ)ρ/2 + (1−τ)XρX/2 + iκ(Xρ−ρX), on every complex 2×2 matrix, are jointly attained exactly when the law passes the even-character test and the coordinates pass one pair-data case. The positive edges of any attainable pair array form the clique on the positive biases, so multiple positive edges without a positive triangle are impossible.

The same angles realize both observations. Their magnitudes come from arccos of the reconstructed or sparse biases, and the sign of one angle chooses the coherence. The real 00 entry and imaginary 10 entry of the output on |0⟩⟨0| identify τ and κ. The forward coherent coefficients and binary or Pauli moment identification are prior work. This inverse gives the exact attainable signed channel set at all boundaries.

**Theorem 1.4 (Logical channels at uniform syndrome probabilities).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddInverse.uniform_channel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddInverse.uniform_channel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Acknowledgement.* Joseph K. Iverson, John Preskill (2020). *Coherence in logical quantum channels*. DOI: [10.1088/1367-2630/ab8e5c](https://doi.org/10.1088/1367-2630/ab8e5c). URL: <https://arxiv.org/abs/1912.04319>.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

Uniform syndrome probabilities admit the entire a = 0 arc, including the three distinct channels (0,−b/2), (0,b/2) and (b,0). At five sites, b = 3/8. The arc has endpoints (0,±3/16) and passes through (3/8,0) at maximum τ.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddInverse.positive_triangle_channel_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddInverse.sparse_channel_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddInverse.syndrome_channel_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddInverse.uniform_channel_iff`
- Dependency: [D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw](OddSyndromeLaw.md)
