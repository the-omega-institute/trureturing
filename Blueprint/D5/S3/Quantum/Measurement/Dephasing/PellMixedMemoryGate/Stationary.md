# Returning the binary mixed memory of a rational half-turn

## Abstract

Stationary binary rational memory and its sharp entropy at a prescribed denominator.

**Theorem 1.1 (The fixed joint gate returns exactly the stationary memories).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_joint_reuse_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_joint_reuse_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write W for the symmetric Hadamard matrix with rows (1,1) and (1,-1). Let A = I + J for a rational skew matrix J with square -I on a nonempty finite data space. The gate W tensor A divided by two returns D in product with the calibrated data output on every rational data density exactly when W D W = 2 D.

**Theorem 1.2 (The fixed rational binary density matrices).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.stationary_mixed_state_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.stationary_mixed_state_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Among symmetric rational trace-one binary matrices, stationarity and positive semidefiniteness hold exactly for D = (I + tW)/2 with 2t squared at most one. The stationary matrix equation fixes the relation between the first diagonal and the off-diagonal entry. The remaining quadratic form gives the bound on t.

**Theorem 1.3 (The linear entropy is one half minus t squared).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_linear_entropy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_linear_entropy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact entropy follows from tracing the square of (I + tW)/2.

**Theorem 1.4 (The entropy is at least one over twice the denominator squared).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_denominator_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_denominator_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive semidefinite stationary state and an integer representation t = a/b with b nonzero, the integer b squared minus twice a squared is positive. The two-adic valuation excludes zero.

**Theorem 1.5 (Pell parameters attain the denominator bound).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_pell_entropy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_pell_entropy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When b squared minus twice a squared equals one, the state with t = a/b is a positive semidefinite trace-one matrix. Its entropy is exactly one over twice b squared.

[Book proof in English](https://books.trureturing.org/omega-unification/en/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-half-catalyst) · [Book proof in Chinese](https://books.trureturing.org/omega-unification/zh/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-half-catalyst) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7407822096)

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_joint_reuse_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_denominator_bound`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_linear_entropy`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.mixed_state_pell_entropy`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.stationary_mixed_state_iff`
- Dependency: [D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal](Diagonal.md)
