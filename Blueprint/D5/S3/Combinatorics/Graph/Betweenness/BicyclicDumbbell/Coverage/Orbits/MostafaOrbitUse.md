# Orbit representatives for subdivision codes

## Abstract

Relabeling core vertices and reordering and reversing slots give graph isomorphisms and preserve the candidate score comparison.

**Theorem 1.1 (Orbit coverage).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitExact.survivor_has_orbitCover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitExact.survivor_has_orbitCover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Every surviving subdivision code has a representative in the orbit cover. Packed slot values encode the endpoints and subdivision length, and their range is sufficient for the specified core and vertex orders.

**Theorem 1.2 (Three-core residual score transfer).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.strict_residual3_of_scores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.strict_residual3_of_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Strict scores on the connected decodings of the explicit three-core key tail imply strictness for every residual three-core candidate. The proof checks the list alignment and the distinguished head representative.

**Theorem 1.3 (Five-core residual score transfer).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.strict_residual5_of_scores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.strict_residual5_of_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Strict scores on the connected decodings of the explicit five-core key list imply strictness for every residual five-core candidate. The proof checks the list alignment and transports scores by graph isomorphism.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitExact.survivor_has_orbitCover`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.strict_residual3_of_scores`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.strict_residual5_of_scores`
