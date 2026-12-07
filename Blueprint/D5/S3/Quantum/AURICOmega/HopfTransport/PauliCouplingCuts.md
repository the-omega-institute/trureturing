# Sharp cuts for the four Pauli labels

## Abstract

Equal Pauli marginals determine three sharp bounds on the distribution of the XOR label.

**Definition 1.1 (Joint law with equal marginals and prescribed XOR law).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts.IsCoupling`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts.IsCoupling` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A joint table is nonnegative. Its row and column sums both give p, and summing all entries with label XOR equal to k gives q at k.

**Theorem 1.2 (The three cut inequalities are necessary and sufficient).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts.exists_coupling_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts.exists_coupling_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p and q be real probability distributions on the four labels 0, X, Y, Z. A joint law with both marginals p and XOR law q exists exactly when 1 − q₀ − qₖ ≤ 2 min(p₀ + pₖ, 1 − p₀ − pₖ) for every k other than 0. The left side is the crossing probability for the cut containing 0 and k. For the reverse implication, split half the mass of each nonzero difference between its two complementary edges. Explicit bounds on the first split, then the difference and sum of the remaining two splits, give a symmetric table. The unused weight at each vertex goes on the diagonal.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts.IsCoupling`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts.exists_coupling_iff`
