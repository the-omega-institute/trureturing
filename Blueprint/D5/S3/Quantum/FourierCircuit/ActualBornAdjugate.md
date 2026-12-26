# Recover the full adjugate from actual Born spinors

## Abstract

Recover the full adjugate from actual Born spinors

**Theorem 1.1 (The signed minors give the actual Born Gram adjugate and its exact null line).**

Lean statement: `D5/S3/Quantum/FourierCircuit/ActualBornAdjugate.actualRankThreeKernelAxis`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/ActualBornAdjugate.actualRankThreeKernelAxis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with four normalized complex spinors. Injectivity of the transposed real Bloch map makes the alternating deleted minors a nonzero axis. The Born Gram is the real Bloch Gram, its kernel is exactly the multiples of the axis and its full adjugate is the outer product of the axis with itself. The nonzero deleted minor follows by extending the independent Bloch rows to an invertible square frame and expanding its determinant along the added row.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/ActualBornAdjugate.actualRankThreeKernelAxis`
