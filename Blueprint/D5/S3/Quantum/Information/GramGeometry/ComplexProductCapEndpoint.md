# Saturation of the complex product cap

## Abstract

The reciprocal product cap determines a finite complex Hermitian matrix of trace one.

**Theorem 1.1 (Uniqueness at the reciprocal cap).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.eq_maximallyMixed_of_product_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.eq_maximallyMixed_of_product_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be Hermitian with trace one on a finite complex product space. Suppose that the real expectation of A on every unit product vector is at most the reciprocal of the joint dimension. Then A is the identity divided by the joint dimension.

Extend the two factors of a chosen unit product vector to orthonormal bases. The product basis readings sum to the trace, so each reading reaches the cap. Spectral decompositions extend these readings to trace pairings with every product of Hermitian matrices. Complex local tomography determines A.

**Theorem 1.2 (Attainment in nonempty dimensions).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.maximallyMixed_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.maximallyMixed_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive local dimensions the scaled identity is Hermitian, has trace one, and satisfies the reciprocal product cap.

**Theorem 1.3 (Rank-five readout).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.rank_five_readout_of_product_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.rank_five_readout_of_product_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be Hermitian with trace one on a complex five-by-five product space. If its real expectation on every unit product vector is at most 1/25, then the trace of AP is 1/5 for each rank-five idempotent P. Here A is the identity divided by 25 and the trace of P equals its rank.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.eq_maximallyMixed_of_product_cap`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.maximallyMixed_feasible`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.rank_five_readout_of_product_cap`
- Dependency: [D5/S3/Quantum/Foundation/ComplexLocalTomography](../../Foundation/ComplexLocalTomography.md)
- Dependency: [D5/S3/Quantum/Matrix/CommutatorGap](../../Matrix/CommutatorGap.md)
