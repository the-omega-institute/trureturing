# Actual shared-row peeling and heterogeneous witness

## Abstract

Exact singleton bottleneck recovery peel

**Theorem 1.1 (Exact actual quartic on one supported coordinate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.quartic_single`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.quartic_single` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected rowQuartic for two single-coordinate real amplitude vectors on the same coordinate equals the diagonal residual t+B_ii-1 times the two squared amplitudes. The singleton bottleneck and uniform coalition perturbation proofs both use this exact support restriction.

**Theorem 1.2 (Saturated singleton capacity is equivalent to the smaller exact shared row cone).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.actual_singleton_bottleneck_peel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.actual_singleton_bottleneck_peel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive risk at most one and a saturated singleton source, feasibility of the full nonnegative shared kernel with all actual protected rowProbability tests is equivalent to feasibility after removing that source and subtracting the exact inward mass 1/t minus t from each remaining column. Necessity uses an explicit finite product-vector perturbation and the protected full-quartic equivalence. Sufficiency uses the literal directed block construction and a weighted Cauchy-Schwarz cross-term estimate. No derivative, limit, decoder symmetry, or restricted adversary support is assumed. The private integer branching and all-CPTP channel attachment remain separate written mathematics.

**Theorem 1.3 (Literal heterogeneous shared row attains the singleton success bound for counts 0,2,5).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.actual_singleton_025_attainer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.actual_singleton_025_attainer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit directed row kernel for the three source capacities 1, 2/3 and 1/6 at risk 5/6 is nonnegative, obeys each exact column budget and passes every protected probability row test. The two-label residual quartic is a sum of nonnegative weighted squares. The actual all-CPTP physical interpretation and singleton lower bound are supplied by the separate written branching reduction.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.actual_singleton_025_attainer`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.actual_singleton_bottleneck_peel`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.quartic_single`
- Dependency: [D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone](IncidenceRecoveryCone.md)
