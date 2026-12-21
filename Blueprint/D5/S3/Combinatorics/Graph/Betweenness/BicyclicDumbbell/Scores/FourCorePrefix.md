# Strict score certificates for the four-core representatives

## Abstract

The first six hundred keys in the ordered four-core list satisfy the strict native score inequality.

**Theorem 1.1 (Ordered four-core key axis).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaK4ExportAxis.exportedKeys4_perm_packedInputKeys4`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaK4ExportAxis.exportedKeys4_perm_packedInputKeys4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The explicit ordered list of 1815 keys is a permutation of the packed representative keys used in the coverage theorem.

**Theorem 1.2 (Strict initial interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix.prefix_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix.prefix_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The first six hundred keys are partitioned into consecutive batches of five. Each batch checks the native strict inequality using its compact geodesic certificate.

**Theorem 1.3 (Sufficiency of the remaining keys).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix.packed_scores4_of_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix.packed_scores4_of_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Strict inequalities for the connected decodings of the remaining 1215 keys, together with the initial interval, yield the strict inequalities for the full packed representative list.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix.packed_scores4_of_tail`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix.prefix_strict`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaK4ExportAxis.exportedKeys4_perm_packedInputKeys4`
