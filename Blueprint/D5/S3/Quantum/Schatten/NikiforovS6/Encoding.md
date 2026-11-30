# Finite encodings of normalized sign data

## Abstract

Finite encodings of normalized sign data

**Theorem 1.1 (exists_core_code).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.exists_core_code`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.exists_core_code` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

Every normalized symmetric sign core has a 15-bit encoding.

**Theorem 1.2 (exists_type_code).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.exists_type_code`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.exists_type_code` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

A row whose first entry is one is encoded by its five remaining signs.

**Theorem 1.3 (pack_bits_lt).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.pack_bits_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.pack_bits_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

Packing n bits gives a natural number below 2ⁿ.

**Theorem 1.4 (testBit_pack_bits).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.testBit_pack_bits`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.testBit_pack_bits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

Reading any of the n positions returns the original bit.

**Theorem 1.5 (positions_complete).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.positions_complete`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.positions_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

For any pair of nonzero indices, the lower-right position table recovers one of the two orientations of that pair.

**Theorem 1.6 (type_vector_injective).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.type_vector_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.type_vector_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

Two different five-bit codes yield different normalized sign vectors.

**Theorem 1.7 (core_matrix_symmetric).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.core_matrix_symmetric`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.core_matrix_symmetric` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

Each coded six-by-six core is symmetric because the paired entries use the same bit.

## References

- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.core_matrix_symmetric`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.exists_core_code`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.exists_type_code`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.pack_bits_lt`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.positions_complete`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.testBit_pack_bits`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Encoding.type_vector_injective`
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction](SpectralReduction.md)
