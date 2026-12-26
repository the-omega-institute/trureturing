# Certified coverage of four- and six-core subdivisions

## Abstract

Endpoint and budget certificates reduce the surviving four- and six-core graphs to explicit lists of representatives.

**Theorem 1.1 (Endpoint classification).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/EndpointCertificate.checkRoute_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/EndpointCertificate.checkRoute_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

A checked endpoint route either exhibits a cut or identifies a canonical endpoint family by core relabeling, slot order and slot reversal. The transport preserves the relevant endpoint and length conditions.

**Theorem 1.2 (Packed move soundness).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/PackedBlocks.covered_of_checkPackedMoves`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/PackedBlocks.covered_of_checkPackedMoves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The budget enumerator covers the admissible extra lengths. A successful packed move check identifies an isomorphic decoded graph in the representative tree.

**Theorem 1.3 (Four-core residual score transfer).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_residual4_of_scores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_residual4_of_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

For a connected code in the residual four-core cover, strict inequalities for all connected representatives decoded from the 1815 packed keys imply the strict inequality for the code. The coverage and key-list equality are proved locally using the checked endpoint routes and packed moves.

**Theorem 1.4 (Six-core residual score transfer).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_residual6_of_scores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_residual6_of_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

For a connected code in the residual six-core cover, strict inequalities for all connected representatives decoded from the 125 packed keys imply the strict inequality for the code. The coverage and key-list equality are proved locally using the checked endpoint routes and packed moves.

**Theorem 1.5 (Strict score transfer).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_of_covered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_of_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

If every connected graph decoded from the keys satisfies the strict count inequality, the same inequality holds for each connected graph covered by the keys. Isomorphism preserves vertex number and the two pair counts.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/EndpointCertificate.checkRoute_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/PackedBlocks.covered_of_checkPackedMoves`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_of_covered`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_residual4_of_scores`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_residual6_of_scores`
