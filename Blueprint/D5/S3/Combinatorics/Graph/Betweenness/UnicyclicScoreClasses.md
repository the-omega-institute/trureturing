# Native geodesic betweenness and degree classes

## Abstract

Native geodesic betweenness and degree classes.

**Theorem 1.1 (mem geodesics).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.mem_geodesics`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.mem_geodesics` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Membership means a walk has length equal to the graph distance.

**Theorem 1.2 (geodesics card pos).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.geodesics_card_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.geodesics_card_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Connectedness supplies a shortest walk between every two endpoints.

**Definition 1.3 (pathFraction).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction`

*Formalization.* `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The number of shortest walks through the evaluated vertex divided by the total number of shortest walks.

**Definition 1.4 (betweenness).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.betweenness`

*Formalization.* `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.betweenness` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The rational sum over distinct unordered endpoints excluding the evaluated vertex.

**Theorem 1.5 (pathFraction swap).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Reversing shortest walks preserves the fraction through the evaluated vertex.

**Theorem 1.6 (pairWeight nonneg).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pairWeight_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pairWeight_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Each guarded endpoint contribution to betweenness is nonnegative.

**Theorem 1.7 (pairWeight eq zero of avoids).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pairWeight_eq_zero_of_avoids`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pairWeight_eq_zero_of_avoids` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

When every geodesic avoids the evaluated vertex the endpoint contribution vanishes.

**Theorem 1.8 (betweenness eq sum pairWeight).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.betweenness_eq_sum_pairWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.betweenness_eq_sum_pairWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The guarded weights sum over ordered representatives of unordered endpoint pairs.

**Theorem 1.9 (active root iff degree ge three).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.active_root_iff_degree_ge_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.active_root_iff_degree_ge_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

A cycle root has a nonempty off-cycle attachment exactly when it is a hub.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.active_root_iff_degree_ge_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.betweenness`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.betweenness_eq_sum_pairWeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.geodesics_card_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.mem_geodesics`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pairWeight_eq_zero_of_avoids`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pairWeight_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction_swap`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest](../ZeroForcing/Unicyclic/NativeForest.md)
