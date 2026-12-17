# Partial transpose of a real product-flat Gram

## Abstract

Second-factor partial transpose for flat real product readouts.

**Theorem 1.1 (The second-factor partial transpose reflects the raw Gram about the identity).**

Lean statement: `D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose.partialTranspose_ofReal_flat_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose.partialTranspose_ofReal_flat_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a real symmetric matrix C on any finite pair of input carriers. Assume its quadratic value on every real product vector is the product of the squared input norms. Complexify C entrywise and transpose the second factor. The resulting matrix is twice the identity minus C.

Subtract the identity so the quadratic values vanish. Polarize in the first factor, using matrix symmetry, and then in the second. The second polarization pairs entries with opposite signs after the second-factor index swap.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose.partialTranspose_ofReal_flat_gram`
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/Bipartite](Bipartite.md)
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
