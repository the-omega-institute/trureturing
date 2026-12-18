# The actual spinor complement and its rank-two Bell cap

## Abstract

The actual spinor complement and its rank-two Bell cap

Wenlin Zhang (AlyciaBHZ) derived the literal complement and Bell cap. Source https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7505589044

**Theorem 1.1 (The scaled spinor complement is a scalar identity plus the Pauli tensor sum).**

Lean statement: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose any finite number n of independently unit-normalized pairs of complex qubit spinors. Use ordered product coordinates and the determinant-one mate J(u) = (−conj(u₁), conj(u₀)). The crossed outer products use u ⊗ J(v) and J(u) ⊗ v. The Pauli convention has upper-right entry x − iy and lower-left entry x + iy, with y = 2 Im(conj(u₀)u₁) for the Bloch vector. For each pair the single-site terms cancel. Subtracting one third of the sum of the crossed terms from identity gives Q. Let T be the sum of the Pauli tensor products built from those same spinors. Each pair contributes one identity term to the cancellation, so 6Q = (6 − n)I + T. For the original four pairs this is 6Q = 2I + T.

**Theorem 1.2 (The absolute-value cap characterizes positivity of the four-pair complement).**

Lean statement: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For four normalized pairs, supply two real unit orthogonal axes on each site and an exact two-mode expression for the actual tensor with real coefficients a and b. Reverse the left axis of each negative coefficient independently to express the same modes with coefficients |a| and |b|. The resulting Pauli tensors P and R are Hermitian involutions. Anticommutation on each site makes them commute, and the traces of P, R and PR vanish. Thus (I − P)(I − R) has trace four and a nonzero column that is a common −1 eigenvector. Testing positivity of 6Q along that column gives |a| + |b| ≤ 2. Conversely, each I + S for S equal to P or R is positive semidefinite because (I + S)ᴴ(I + S) = 2(I + S). At the cap, the identity term (2 − |a| − |b|)I and the two terms |a|(I + P) and |b|(I + R) have nonnegative weights. Their sum is 6Q, so Q is positive semidefinite. This includes zero coefficients and equality. Positivity implies the original signed cap a + b ≤ 2. When the supplied coefficients are the actual nonnegative singular values, positivity caps their sum.

Zhang also reported an exact rational interval replay excluding the common real Hadamard joint-eigenframe slice with three rank-three sector Grams and orthogonal kernels, including unbalanced profiles. The reported [0,3]³ certificate has 688 splits and 689 leaves (14 PSD, 331 paired Heron, 344 cap) and depth 16. The original registration records this written certificate and its replay. The exclusion concerns that slice.

General extraction of the real SVD axes and rank-to-frame assembly remain open for the literal chart. Physical assembly of the chart and sector positivity for arbitrary common-C3 inputs, general shared-frame existence, and unrestricted MUB6 also remain open.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap`
