# Discrimination under flat-basis dephasing

## Abstract

Exact discrimination of equiprobable flat-basis inputs under computational-basis pinching.

**Theorem 1.1 (Optimal discrimination of the commuting spectra).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_success`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_success` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a positive dimension d and a real parameter eta at most one. The algebraic weight for a basis outcome j given input a is eta/d plus 1-eta if j=a. The score is the uniform average of the resulting conditional success weights. For every nonnegative column-stochastic measurement array the score is at most 1-eta+eta/d. The identity array has this score. The weights are probabilities for eta in the closed unit interval. Its diagonal terms attain the bound because each column of any competing array sums to one.

**Theorem 1.2 (Born-rule discrimination in the common eigenbasis).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_born_success`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_born_success` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive dimension d and eta at most one, a family of positive semidefinite complex effects summing to the identity has mean Born score at most 1-eta+eta/d on the commuting spectra. On the closed unit interval for eta this is a discrimination probability. Taking the real diagonals of the effects gives a column-stochastic array with exactly the same score. The rank-one coordinate projectors are positive semidefinite, sum to the identity, and attain the score.

**Theorem 1.3 (Optimal discrimination after computational-basis pinching).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_dephasing_success`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_dephasing_success` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d be positive and eta be at most one. Let U be a square unitary matrix whose entries have squared modulus 1/d. The uniformly distributed input labels are its column projectors. Partial computational-basis pinching sends each column projector P to (1-eta)P + eta I/d. On the closed unit interval this output is a density matrix. For every complex positive measurement summing to the identity the one-copy Born score is bounded by 1-eta+eta/d. The column projectors of U again form a measurement and achieve the bound.

**Theorem 1.4 (Eight Walsh inputs attain the exact one-copy bound).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.walsh_eight_optimal_success`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.walsh_eight_optimal_success` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take eta at most one and partially pinch the eight normalized Walsh column projectors. Every family of eight positive semidefinite effects summing to the identity has mean Born score at most 1-7 eta/8. For eta in the closed unit interval this is the success probability with equal priors. The Walsh column projectors are positive semidefinite, sum to the identity, and give equality.

**Theorem 1.5 (The eight Walsh outputs share the same diagonal).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.walsh_eight_dephased_state`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.walsh_eight_dephased_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any Walsh label a and any real eta, the matrix obtained by partial pinching is (1-eta) times the Walsh column projector plus eta times I/8. The algebraic identity holds outside the physical parameter interval as well. At eta=1 every label gives the same output I/8.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_born_success`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_dephasing_success`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.optimal_success`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.walsh_eight_dephased_state`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.walsh_eight_optimal_success`
