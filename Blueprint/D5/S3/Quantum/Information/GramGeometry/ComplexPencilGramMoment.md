# The Haar Gram moment of a rectangular pencil

## Abstract

A rectangular complex matrix pencil has a Haar Gram moment given by two partial traces.

**Theorem 1.1 (Mean trace of the square of the Gram matrix).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/ComplexPencilGramMoment.firstColumn_gram_trace_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/ComplexPencilGramMoment.firstColumn_gram_trace_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive coefficient dimension d, form a rectangular pencil P by weighting d complex matrices by the entries of the first column of a Haar unitary. The mean trace of the square of the right Gram matrix equals the sum of the traces of the squares of the two marginal Gram matrices, divided by d(d+1). One pairing gives the right marginal. Rectangular trace cyclicity turns the crossed pairing into the left marginal.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/ComplexPencilGramMoment.firstColumn_gram_trace_sq`
- Dependency: [D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments](../../RandomCircuits/HaarFirstColumnMoments.md)
