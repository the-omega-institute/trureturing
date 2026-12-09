# Returning the diagonal memory of a rational half-turn

## Abstract

Exact diagonal memory return and its minimum linear entropy.

**Theorem 1.1 (Each positive probability has even multiplicity).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_memory_return_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_memory_return_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A = I + J for a rational skew matrix J with square -I on a nonempty finite data space. A rational orthogonal joint gate returns the nonnegative diagonal memory in product with A rho A transpose divided by two for every rational data density exactly when each positive memory weight occurs an even number of times. The maximally mixed input fixes the memory eigenspaces. A coordinate ray fixes one data direction in each eigenspace. The resulting rational Gram matrix gives the parity constraint, and pairing memory coordinates constructs the gate.

**Theorem 1.2 (Reusable diagonal memory has linear entropy at least one half).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_linear_entropy_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_linear_entropy_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The diagonal probabilities sum to one. Every positive probability occurs at least twice, so each is at most one half. Summing their squares bounds the purity by one half.

**Theorem 1.3 (The uniform two-slot memory attains the bound).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_entropy_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_entropy_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two weights are one half each. They sum to one and have linear entropy one half. The parity classification supplies the exact rational joint gate for every admissible data half-turn.

[Book proof in English](https://books.trureturing.org/omega-unification/en/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-diagonal-observer-floor) · [Book proof in Chinese](https://books.trureturing.org/omega-unification/zh/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-diagonal-observer-floor) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7407822096)

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_entropy_attainment`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_linear_entropy_lower`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.diagonal_memory_return_iff`
- Dependency: [D5/S3/Geometry/Orthogonality/RationalHalfFidelity](../../../../Geometry/Orthogonality/RationalHalfFidelity.md)
