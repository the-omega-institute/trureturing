# Maximizing coins for finite Hadamard walks

## Abstract

Exact equality for the full-mode geometric entanglement of a finite cycle walk.

**Definition 1.1 (Real basis-coin amplitudes).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.amplitudeRow`

*Formalization.* `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.amplitudeRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

At position x in mode zero, take the real parts of the actual walk amplitudes for basis coins (1,0) and (0,1).

**Definition 1.2 (Response to the initial coin).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.responseRow`

*Formalization.* `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.responseRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

If the basis amplitudes are a and b, the row is (a²−b², 2ab).

**Definition 1.3 (Measured Bloch coordinates).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.coinZX`

*Formalization.* `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.coinZX` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For a unit coin the two coordinates are Z = |c₀|²−|c₁|² and X = 2 Re(conj(c₀)c₁).

**Theorem 1.4 (Probability difference across a mirror pair).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.response_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.response_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

The difference between the mode-zero probability at x and the mode-one probability at −x is the response row applied to the initial coin's (Z,X) coordinates.

**Theorem 1.5 (Exact equality and mirror balance).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For every positive cycle size, time and unit coin, equality with the circular coin holds exactly when every mirror pair has equal probabilities. Equivalently each response row annihilates (Z,X). The fixed pair masses follow from reflection and coin normalization in the original walk. At a balanced profile, take a nonnegative optimal product factorization. If a vacuum coordinate vanishes, only that mode can contribute. Using equal local coordinates on its mirror pair and vacuum factors elsewhere attains at least that value with every vacuum coordinate positive. With the spectators fixed, the two-factor spectral root increases strictly when the pair product decreases at fixed pair sum. The other pairs use the nonstrict comparison. Balanced profiles have equal individual probabilities, so phase invariance gives the converse.

**Theorem 1.6 (Determinant criterion for rank two).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.response_rank_two_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.response_rank_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

The response determinant is twice the amplitude determinant times the amplitude dot product. Rank two occurs exactly when some two amplitude rows have nonzero determinant and nonzero dot product.

**Theorem 1.7 (Maximizers when the response rows span a line).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_rank_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_rank_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

Norm conservation ensures a nonzero amplitude row and therefore a nonzero response row. When every two-row determinant vanishes, one equation suffices and its Bloch-sphere section is a great circle.

**Theorem 1.8 (Maximizers when the response rows span the plane).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_iff_circular_of_rank_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_iff_circular_of_rank_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

Two independent response equations force Z = X = 0. For a unit coin this means c₁ = ±i c₀, the two circular rays.

**Theorem 1.9 (The initial and first-step maximizing loci).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_zero_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_zero_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

At time zero the sole nonzero row is (1,0) at position zero. At time one it is (0,1) at position −1. The maximizers consequently satisfy Z = 0 at time zero and X = 0 at time one, for every positive cycle size.

**Theorem 1.10 (Maximizers common to every time).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.all_times_iff_circular`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.all_times_iff_circular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

Steps zero and one together force both measured Bloch coordinates to vanish. The two circular rays satisfy every response equation at every time.

**Theorem 1.11 (Explicit rows at step three).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.three_step_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.three_step_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

On every cycle of size at least five, the amplitudes at positions −3, −1 and 1 are (1,1), (2,0) and (−1,1) times a common factor 1/(√2)³. The only nontrivial position collisions in these computations would require p to divide 2 or 4.

**Theorem 1.12 (Step-three maximizers).**

Lean statement: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_three_iff_circular`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_three_iff_circular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

The rows at −3 and −1 have nonzero determinant and dot product. The two circular rays are the entire maximizing set at step three for p ≥ 5.

## References

- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.all_times_iff_circular`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.amplitudeRow`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.coinZX`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_iff`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_iff_circular_of_rank_two`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_rank_one`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_three_iff_circular`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.equality_zero_one`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.responseRow`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.response_difference`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.response_rank_two_iff`
- Truth anchor: `D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality.three_step_rows`
- Dependency: [D5/S3/Quantum/Walks/SymmetricCoinMaximalWalkEntanglement](SymmetricCoinMaximalWalkEntanglement.md)
