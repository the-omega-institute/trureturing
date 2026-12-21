# Exact finite graph score computation

## Abstract

The finite score check computes the same strict inequality as the native betweenness definition.

**Theorem 1.1 (Geodesic table scores).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastGeodesics.fastScore_eq_betweenness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastGeodesics.fastScore_eq_betweenness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The adjacency-matrix powers count walks at each length. The first nonempty walk layer provides the graph distance and shortest-walk count. The product of the counts from each endpoint to an intermediate vertex counts the shortest walks passing internally through that vertex when the distances add correctly. The resulting normalized sum equals native betweenness.

**Theorem 1.2 (Sound strict score check).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastCertificate.fastCheckCode_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastCertificate.fastCheckCode_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

For a subdivision code satisfying the candidate predicate, a successful fast score check implies that four times its discordant count is strictly less than its vertex count minus six times its concordant count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastCertificate.fastCheckCode_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastGeodesics.fastScore_eq_betweenness`
