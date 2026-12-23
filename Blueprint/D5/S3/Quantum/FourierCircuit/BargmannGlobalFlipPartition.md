# Complete multipartite support and profile constraints from local flip laws

## Abstract

Complete multipartite support and profile constraints from local flip laws.

**Theorem 1.1 (Any two active edge labels coincide and the zero relation is an equivalence).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.global_flip_partition`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.global_flip_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a symmetric edge label L with zero diagonal and symmetric ordered Born profile P, assume every triangle forbids a singleton active edge, any two incident nonzero labels agree, and across a triangle with one zero edge the two nonzero edges incident at the other vertex have equal Born profiles. Then all nonzero labels coincide, the zero relation is an equivalence, and the profile is constant between two distinct equivalence classes. The nonzero support is complete multipartite.

**Theorem 1.2 (All three-edge flips cannot preserve the oriented loops of the uniform four-site chart).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.uniform_four_site_flip_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.uniform_four_site_flip_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let one complex cyclic Born triple satisfy the normalized plus-closure conditions, and assume its first cyclic transport factor z has nonzero imaginary part. The six edge flags encode z or its conjugate on edges 01, 02, 03, 12, 13 and 23, with reverse traversal conjugating the factor. If the three oriented products on triangles 012, 013 and 023 are each invariant under conjugating all three factors, each triangle would have to have a uniform orientation around its loop. The three orientation equations contradict each other. This theorem gives the uniform-factor obstruction in the explicit transport chart. The common Galois action and the identification of the oriented physical transport remain separate obligations.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.global_flip_partition`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.uniform_four_site_flip_impossible`
- Dependency: [D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands](BargmannZeroRadicands.md)
