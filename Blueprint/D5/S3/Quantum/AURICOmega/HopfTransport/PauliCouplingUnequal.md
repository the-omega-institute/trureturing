# Minimum Bell-weight negativity for two Pauli marginals

## Abstract

The largest marginal probabilities determine the least attainable Bell-weight negativity.

**Definition 1.1 (Joint table with two prescribed marginals).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal.HasMarginals`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal.HasMarginals` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each entry is nonnegative. The row and column sums give the two specified probability vectors.

**Theorem 1.2 (Sharp minimum over joint tables).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal.minimum_bell_weight_negativity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal.minimum_bell_weight_negativity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a and b be the largest weights in the left and right Pauli marginals. For a joint table with those marginals, let q be its XOR law. The smallest value of max(0, max q − 1/2) is max(0, a + b − 3/2), and a joint table attains it. Rearrange the columns so that a chosen XOR label corresponds to the diagonal. A mass transfer in a two-by-two subtable lowers its diagonal sum while preserving both marginals whenever a positive diagonal entry has positive mass outside its row and column. This gives the minimum for each individual XOR label. A convex interpolation then gives an attaining law for the global minimum. In the prepared-singlet Pauli model the scalar is the negativity of the Bell-diagonal output.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal.HasMarginals`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal.minimum_bell_weight_negativity`
