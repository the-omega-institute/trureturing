# The actual spinor complement and its rank-two Bell cap

## Abstract

The actual spinor complement and its rank-two Bell cap

Wenlin Zhang (AlyciaBHZ) derived the literal complement and Bell cap in PR #41616. Original registration https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7505589044.

**Theorem 1.1 (The actual complement of four spinor pairs becomes the literal Pauli operator).**

Lean statement: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose four pairs of independently unit-normalized complex qubit spinors. Use ordered product coordinates and the determinant-one mate J(u) = (−conj(u₁), conj(u₀)). The crossed outer products use u ⊗ J(v) and J(u) ⊗ v. The Pauli convention has upper-right entry x − iy and lower-left entry x + iy, with y = 2 Im(conj(u₀)u₁) for the Bloch vector. For each pair the single-site terms cancel. Subtracting one third of the sum of the crossed terms from identity gives Q. Then 6Q equals twice identity plus the sum of the four Pauli tensor products built from those same spinors.

**Theorem 1.2 (Actual complement positivity bounds the sum of two supplied coefficients).**

Lean statement: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Supply two real unit orthogonal axes on each site, a two-mode expression for the actual tensor, and positive semidefiniteness of Q. Anticommutation on each site makes the paired Pauli tensors P and R commute and square to identity. The traces of P, R and PR vanish. Thus (I − P)(I − R) has trace four. A nonzero column is a common eigenvector with eigenvalue −1 for both tensors. Testing positivity of 6Q along that column gives a + b ≤ 2 for all supplied real coefficients, including zero coefficients and equality. When the supplied coefficients are the actual nonnegative singular values, the same bound caps their sum.

Zhang also reported an exact rational interval replay excluding the common real Hadamard joint-eigenframe slice with three rank-three sector Grams and orthogonal kernels, including unbalanced profiles. The reported [0,3]³ certificate has 688 splits and 689 leaves (14 PSD, 331 paired Heron, 344 cap) and depth 16. The original registration records this written certificate and its replay. The exclusion concerns that slice.

General extraction of the real SVD axes and rank-to-frame assembly remain open for the literal chart. Physical assembly of the chart and sector positivity for arbitrary common-C3 inputs, general shared-frame existence, and unrestricted MUB6 also remain open. The #41463 and #43224 developments concern separate routes.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap`
