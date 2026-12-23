# The Bell-diagonal region for two prescribed Pauli marginals

## Abstract

Three binary cuts decide whether a Bell-diagonal law can arise from fixed Pauli marginals.

**Theorem 1.1 (A sharp test for the joint table).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts.exists_coupling_iff_cuts`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts.exists_coupling_iff_cuts` (`✓ std3`). ∎

*Citation.* Marie Mauhar, Joseph Rusinko, Zoe Vernon (2017). *H-Representation of the Kimura-3 Polytope for the m-Claw Tree*. DOI: [10.1137/15M1051890](https://doi.org/10.1137/15M1051890). URL: <https://arxiv.org/abs/1409.4130v2>.

*Commentary.*

Give the left, right and XOR labels probability laws p, r and q. For each nonidentity label k, let s, t and u be their masses outside the pair consisting of identity and k. A nonnegative joint table with all three specified laws exists precisely when every cut has u between |s − t| and min(s + t, 2 − s − t). Each cut follows by summing the entries of the joint table into four binary outcomes. For sufficiency, eliminate six free cells from the sixteen nonnegativity constraints. The cut and marginal inequalities imply the resulting bounds. Restoring the eliminated cells one at a time recovers a joint table. The criterion is the three-leaf specialization of the cited theorem.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts.exists_coupling_iff_cuts`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal](PauliCouplingUnequal.md)
