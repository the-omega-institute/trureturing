# The exact quantum value of two squares sharing a vertex

## Abstract

The two squares sharing a vertex have quantum maximum one plus three times the square root of three, attained on two qubits.

**Definition 1.1 (Edge observable).**

Lean statement: `D5/S3/QuantumContext/HossainTwoSquares.Observable`

*Formalization.* `D5/S3/QuantumContext/HossainTwoSquares.Observable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tahmeed Hossain (2026). *Outerplanarity decides all-versus-nothing proofs of contextuality*. DOI: [10.48550/arXiv.2612.00315](https://doi.org/10.48550/arXiv.2612.00315). URL: <https://arxiv.org/abs/2612.00315v1>.

*Commentary.*

An observable in a ring with star is fixed by star and squares to the identity. For bounded operators on a complex Hilbert space, star is the Hilbert-space adjoint.

**Definition 1.2 (One square of observables).**

Lean statement: `D5/S3/QuantumContext/HossainTwoSquares.Square`

*Formalization.* `D5/S3/QuantumContext/HossainTwoSquares.Square` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tahmeed Hossain (2026). *Outerplanarity decides all-versus-nothing proofs of contextuality*. DOI: [10.48550/arXiv.2612.00315](https://doi.org/10.48550/arXiv.2612.00315). URL: <https://arxiv.org/abs/2612.00315v1>.

*Commentary.*

The four edges in cyclic order are a, b, c, d. Each adjacent pair commutes, including a and d at the shared vertex.

**Definition 1.3 (Realization of H8).**

Lean statement: `D5/S3/QuantumContext/HossainTwoSquares.Realization`

*Formalization.* `D5/S3/QuantumContext/HossainTwoSquares.Realization` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tahmeed Hossain (2026). *Outerplanarity decides all-versus-nothing proofs of contextuality*. DOI: [10.48550/arXiv.2612.00315](https://doi.org/10.48550/arXiv.2612.00315). URL: <https://arxiv.org/abs/2612.00315v1>.

*Commentary.*

Proposition S11(c) labels the squares by 0-1-2-3-0 and 0-4-5-6-0. Their edge sequences are a, b, c, d and p, q, r, s. The four cross-square commutations between a or d and p or s complete the pairwise commutations at vertex zero.

**Definition 1.4 (Seven context products).**

Lean statement: `D5/S3/QuantumContext/HossainTwoSquares.context`

*Formalization.* `D5/S3/QuantumContext/HossainTwoSquares.context` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tahmeed Hossain (2026). *Outerplanarity decides all-versus-nothing proofs of contextuality*. DOI: [10.48550/arXiv.2612.00315](https://doi.org/10.48550/arXiv.2612.00315). URL: <https://arxiv.org/abs/2612.00315v1>.

*Commentary.*

In vertex order the products are (ad)(ps), ab, bc, cd, pq, qr, rs. All factors within each context commute.

**Definition 1.5 (Odd context signing).**

Lean statement: `D5/S3/QuantumContext/HossainTwoSquares.OddSigning`

*Formalization.* `D5/S3/QuantumContext/HossainTwoSquares.OddSigning` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tahmeed Hossain (2026). *Outerplanarity decides all-versus-nothing proofs of contextuality*. DOI: [10.48550/arXiv.2612.00315](https://doi.org/10.48550/arXiv.2612.00315). URL: <https://arxiv.org/abs/2612.00315v1>.

*Commentary.*

Each of the seven real signs is either one or minus one and their product is minus one.

**Definition 1.6 (Signed state expectation).**

Lean statement: `D5/S3/QuantumContext/HossainTwoSquares.quantumScore`

*Formalization.* `D5/S3/QuantumContext/HossainTwoSquares.quantumScore` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tahmeed Hossain (2026). *Outerplanarity decides all-versus-nothing proofs of contextuality*. DOI: [10.48550/arXiv.2612.00315](https://doi.org/10.48550/arXiv.2612.00315). URL: <https://arxiv.org/abs/2612.00315v1>.

*Commentary.*

Sum the seven signed real parts of the state evaluations of the corresponding context products.

**Definition 1.7 (Admissible quantum scores).**

Lean statement: `D5/S3/QuantumContext/HossainTwoSquares.quantumScores`

*Formalization.* `D5/S3/QuantumContext/HossainTwoSquares.quantumScores` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tahmeed Hossain (2026). *Outerplanarity decides all-versus-nothing proofs of contextuality*. DOI: [10.48550/arXiv.2612.00315](https://doi.org/10.48550/arXiv.2612.00315). URL: <https://arxiv.org/abs/2612.00315v1>.

*Commentary.*

For each Lean universe u, take all realizations by bounded operators on any complete complex Hilbert space in that universe, all complex linear states taking the identity to one and taking a nonnegative real part on each T-adjoint times T, and all odd signings.

**Theorem 1.8 (An attained quantum maximum).**

$$\operatorname{IsGreatest}\left(quantumScores, 1 + 3\sqrt{3}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumContext/HossainTwoSquares.result` (`✓ std3`). ∎

*Resolves.* `Problems/hossain-2026-two-squares-quantum-value` (proved) by `D5/S3/QuantumContext/HossainTwoSquares.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hossain-2026-two-squares-quantum-value","declaration_gid":"D5/S3/QuantumContext/HossainTwoSquares.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tahmeed Hossain (2026). *Outerplanarity decides all-versus-nothing proofs of contextuality*. DOI: [10.48550/arXiv.2612.00315](https://doi.org/10.48550/arXiv.2612.00315). URL: <https://arxiv.org/abs/2612.00315v1>.

*Commentary.*

In every universe the stated endpoint belongs to quantumScores and bounds every element of that set. This determines the supremum in Section S6 for the H8 arrangement named in Proposition S11(c). The general question in Section S6 concerns all outerplanar arrangements without an even Hamiltonian cycle.

Rescale the edges by signs so the only negative context is the shared vertex. For either square, set t = sqrt(3), X = a + c - tb and Y = 2c - a - td. Expanding 2X squared plus Y squared gives 18I - 4t(ab + bc + cd) + 2t ad. The two terms involving ac and ca cancel separately, using only the incident commutations. For the commuting central involutions A = ad and B = ps, the joint projections P++ and P-- give P++ + 3P-- = I - (A+B)/2 + AB. Combining these three nonnegative contributions bounds the score.

For attainment, put the six Pauli directions at angles k pi/6 in the order a, b, c, d, q, r, alternating the qubit and using the normalized Bell vector. Repeat d at p and a at s. The unsigned expectations in vertex order are one, five copies of sqrt(3)/2, and minus sqrt(3)/2. The only negative sign is at vertex six. The orthonormal-coordinate matrix-to-operator equivalence preserves the products and adjoints, and the induced vector state gives the same expectations.

## References

- Truth anchor: `D5/S3/QuantumContext/HossainTwoSquares.Observable`
- Truth anchor: `D5/S3/QuantumContext/HossainTwoSquares.OddSigning`
- Truth anchor: `D5/S3/QuantumContext/HossainTwoSquares.Realization`
- Truth anchor: `D5/S3/QuantumContext/HossainTwoSquares.Square`
- Truth anchor: `D5/S3/QuantumContext/HossainTwoSquares.context`
- Truth anchor: `D5/S3/QuantumContext/HossainTwoSquares.quantumScore`
- Truth anchor: `D5/S3/QuantumContext/HossainTwoSquares.quantumScores`
- Truth anchor: `D5/S3/QuantumContext/HossainTwoSquares.result`
