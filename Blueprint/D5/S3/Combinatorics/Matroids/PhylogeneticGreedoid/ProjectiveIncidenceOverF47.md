# Three families of directions over the field of order 47

## Abstract

Three families of 105 directions in the projective plane over the field of order 47 admit a common transversal line.

Work in a three-dimensional vector space over the field of order 47. A nonzero vector represents its one-dimensional subspace. A nonzero linear functional represents the projective line of directions in its kernel. Every line has the same number of representing functionals, so counting functionals gives the uniform proportion of lines.

**Theorem 1.1 (First incidence moment).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.first_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.first_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

For 105 nonzero indexed vectors, sum over the 103822 nonzero functionals the number of vectors they annihilate. Each vector has 2208 nonzero annihilators, giving the sum 231840.

**Theorem 1.2 (Second incidence moment).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.second_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.second_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

If every two differently indexed vectors are linearly independent, the sum of the squares of the same counts is 734160. The diagonal terms contribute 231840. Each of the 105 times 104 ordered off-diagonal pairs contributes 46.

**Theorem 1.3 (Proportion of lines meeting a family).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.meeting_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.meeting_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

Cauchy–Schwarz bounds the number of nonzero functionals annihilating at least one of the 105 vectors. The total count squared is at most this number times the second moment. The resulting fraction is at least 30240/42883, which exceeds two thirds.

**Theorem 1.4 (A dependent transversal triple).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey (2018). *Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities*. DOI: [10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322). URL: <https://arxiv.org/abs/1710.10322v3>.

*Commentary.*

In the three-dimensional space over the field of order 47, take three indexed families of 105 vectors each. Within each family, assume that vectors at distinct indices are linearly independent. Each index has a distinct partner, so every vector is nonzero. The proportions of lines meeting the three families sum to more than two. Some line meets all three. One vector from each family then lies in the kernel of the same nonzero functional, giving a dependent triple. This is the finite incidence argument used in the local reconstruction code lower bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.first_moment`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.incidence`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.meeting_bound`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.second_moment`
