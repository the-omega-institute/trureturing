# Finite subdivision reduction for small bicyclic graphs

## Abstract

The remaining strict inequality for graphs with leaves of orders ten through sixteen reduces to a finite enumeration of subdivision codes.

**Theorem 1.1 (Subdivision into trails).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaSubdivision.subdivision_collection`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaSubdivision.subdivision_collection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Nonregular vertices are endpoints of trails whose internal vertices have degree two. The trails partition the edge set, retaining endpoint incidences and lengths.

**Theorem 1.2 (Small-order counterexample reduction).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaFiniteReduction.counterexample_yields_candidate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaFiniteReduction.counterexample_yields_candidate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

A counterexample to the small-order strict count inequality yields a finite subdivision code representing an isomorphic graph. The exceptional degree profile bounds the core order by six.

**Theorem 1.3 (Finite enumeration covers candidates).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover.candidate_has_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover.candidate_has_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Endpoint relabeling and slot sorting preserve the subdivision graph up to isomorphism. The degree and length constraints place every candidate in the enumerated cover after recoding.

**Theorem 1.4 (Transfer from the finite check).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover.strict_small_leaves_of_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover.strict_small_leaves_of_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

If the Boolean cover check equals true, the certified strict count inequality transports along graph isomorphisms to every connected bicyclic graph with a leaf and order between ten and sixteen inclusive.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover.candidate_has_cover`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover.strict_small_leaves_of_cover`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaFiniteReduction.counterexample_yields_candidate`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaSubdivision.subdivision_collection`
