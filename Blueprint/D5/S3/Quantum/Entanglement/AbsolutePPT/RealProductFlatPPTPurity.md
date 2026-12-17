# Purity of a real product-flat PPT Gram

## Abstract

Purity bound for real product-flat Grams with positive partial transpose.

**Theorem 1.1 (The raw purity is at most the dimension plus twice its integer half).**

Lean statement: `D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatPPTPurity.raw_purity_le_of_real_product_flat_ppt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatPPTPurity.raw_purity_le_of_real_product_flat_ppt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real positive Gram C has the identity quadratic values on all real product vectors. Suppose its complex second-factor partial transpose is positive. The purity bound in dimension N is N plus twice the floor of N/2. For two factors of dimension five this is 49 in raw units.

Center the spectrum by subtracting one from each eigenvalue. Partial transpose and positivity place the centered eigenvalues between minus one and one. The positive and negative parts have equal total mass, bounded by the smaller of their index counts. Each squared centered eigenvalue is bounded by its absolute value.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatPPTPurity.raw_purity_le_of_real_product_flat_ppt`
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose](RealProductFlatTranspose.md)
- Dependency: [D5/S3/QuantumBounds/SpectralTracePrefix](../../../QuantumBounds/SpectralTracePrefix.md)
