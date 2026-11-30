# Finite-record visibility with an untouched reference

## Abstract

A unitary Heisenberg eigenmode controls visibility in the complete repeated-instrument record.

**Definition 1.1 (Joint record and reference).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility.wordRecord`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility.wordRecord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hai Wang (2026). *Quantum Time Series Theory: Stationary Processes, Memory Spectra, and Measurement Records*. DOI: [10.48550/arXiv.2611.23809](https://doi.org/10.48550/arXiv.2611.23809). URL: <https://arxiv.org/abs/2611.23809v3>.

*Commentary.*

For a normalized Kraus family and a joint density input, each fine word acts on memory while the reference is untouched. Its subnormalized reference state contributes to the diagonal block at the chosen record label. Recording each letter's outcome retains the entire observed word. A coarser label retains a function of that word. Coordinate zero of the fine word is the latest step.

**Theorem 1.2 (Visibility from a one-step residual).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility.word_record_residual_visibility`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility.word_record_residual_visibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hai Wang (2026). *Quantum Time Series Theory: Stationary Processes, Memory Spectra, and Measurement Records*. DOI: [10.48550/arXiv.2611.23809](https://doi.org/10.48550/arXiv.2611.23809). URL: <https://arxiv.org/abs/2611.23809v3>.

*Commentary.*

If the operator-norm residual of a unitary U for a scalar lambda is at most epsilon, contractivity and the iterate recurrence bound the n-step residual by epsilon times the sum of the first n powers of the modulus of lambda. Stack the fine Kraus words to form an isometry. The two placements of U give purified outputs whose overlap modulus is at least the modulus of lambda to the nth power minus that residual allowance, clipped below at zero. Tracing out memory and the purification and reading the classical word contracts trace distance. The final-memory unitary leaves the observed word and retained reference invariant. Half the trace norm of the record difference is at most the square root of one minus the squared overlap bound. At zero residual the bound becomes the square root of one minus the modulus of lambda to the power 2n. The result uses the driven Heisenberg map of the same instrument at each step. Wang's Theorem VI.9 concerns exact invisibility in the preserved-block setting. The classification in Section IX(ii) remains open.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility.wordRecord`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility.word_record_residual_visibility`
- Dependency: [D5/S3/Quantum/Divergence/FaithfulConditionalGap](../Divergence/FaithfulConditionalGap.md)
- Dependency: [D5/S3/Quantum/Information/PartialTrace/Isometries](../Information/PartialTrace/Isometries.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/PureDistance](../ProcessReconstruction/PureDistance.md)
- Dependency: [D5/S3/Quantum/QuantumChannels/ConcealmentKernelNecessityRefutation](ConcealmentKernelNecessityRefutation.md)
- Dependency: [D5/S3/Quantum/QuantumChannels/KrausWordStrictPositivity](KrausWordStrictPositivity.md)
- Dependency: [D5/S3/Quantum/Recovery/QubitActualResidualGeometry](../Recovery/QubitActualResidualGeometry.md)
