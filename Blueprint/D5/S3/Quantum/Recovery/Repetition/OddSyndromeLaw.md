# Odd repetition syndrome law

## Abstract

Even endpoint characters determine the entire law of the observed adjacent checks.

**Theorem 1.1 (Actual branch probabilities and even endpoint moments).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.syndrome_law_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.syndrome_law_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

The pushforward of independent flip weights groups a word with its complement. Every even endpoint product is constant on the complementary pair. Its expectation is the product of the means on the selected sites.

**Theorem 1.2 (Pair observables as adjacent-check paths).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.pair_moment_path`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.pair_moment_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

Let sⱼ be the sign, +1 or −1, of the check between sites j and j+1. Accumulate adjacent checks from the first site. The XOR of the two endpoint prefixes is the bit for the product of the signs on the intervening path. On a physical word this product is the product of the two endpoint signs.

**Theorem 1.3 (Exact consistency of a full syndrome law).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.syndrome_law_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.syndrome_law_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

Pair moments must equal the corresponding products of the candidate means. For each even endpoint set, partition it into disjoint pairs and multiply their pair moments. Every such partition has the same product when the pair checks pass. The resulting product must equal the observed character moment. The empty set checks total mass.

Relative signs to the first site determine a complementary pair. A subset of the other sites gives a character by adjoining the first site when needed to make its size even. Summing products of these characters gives the diagonal kernel, so the exact character identities determine every syndrome probability.

**Theorem 1.4 (Uniform law from fair site signs).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.uniform_syndrome`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.uniform_syndrome` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

The two words in each syndrome fiber have equal mass 2^(−2r−1) when every site is fair.

**Theorem 1.5 (Uniform pair moments with a nonzero four-site moment).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.perturbed_law_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.perturbed_law_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Wagner, Hermann Kampermann, Dagmar Bruß, Martin Kliesch (2022). *Pauli channels can be estimated from syndrome measurements in quantum error correction*. DOI: [10.22331/q-2022-09-19-809](https://doi.org/10.22331/q-2022-09-19-809). URL: <https://arxiv.org/abs/2107.14252v2>.

*Commentary.*

For at least five sites the law μ(s) = 2^(−2r)(1 + s₁s₃/2) on adjacent-check signs is positive and normalized. The character on sites {1,2,3,4} has mean 1/2. All pair moments are zero, so their required product for these four sites is zero. Orthogonality follows because multiplication of endpoint characters is symmetric difference.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.pair_moment_path`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.perturbed_law_counterexample`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.syndrome_law_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.syndrome_law_moments`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.uniform_syndrome`
- Dependency: [D5/S3/Quantum/Recovery/Repetition/OddRound](OddRound.md)
