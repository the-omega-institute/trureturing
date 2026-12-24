# Quantum channel for a finite reindexing

## Abstract

Relabel a finite quantum channel along a change of computational index.

**Definition 1.1 (A finite index equivalence gives a quantum channel).**

Lean statement: `D5/S3/Quantum/Foundation/FiniteStateChannelReindex.reindex`

*Formalization.* `D5/S3/Quantum/Foundation/FiniteStateChannelReindex.reindex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the index equivalence to reindex the rows and columns of an input matrix. The resulting star-algebra map is completely positive. Its trace is fixed because the equivalence permutes the finite sum over the diagonal. The channel is used when the Bell and recovery proofs compare their finite index carriers.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/FiniteStateChannelReindex.reindex`
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](FiniteStateChannel.md)
