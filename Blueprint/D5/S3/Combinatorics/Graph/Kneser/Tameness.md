# Layer matchings for Kneser tameness

## Abstract

Layer matchings and minimum covers in the Kneser range of Question 9.1.

The vertices of K(n,k) are all k-element subsets of Fin n. Adjacency is disjointness. For each distinct A and B, including disjoint A and B, put d = dist(A,B). The three bipartite layer graphs have tagged sides and edges at exactly d−1, d, and d+1, respectively. Layer 0 uses the full opposite plus set. Layer 1 first excludes the zero layer on each side.

The matching formulation requires equal degrees and a perfect matching in each layer. Strong tameness adds a minimum-cover condition on the minus and one layers. The controlled-transport equivalence for distinct reachable centers is proved in the transport formulation of Question 9.1.

**Theorem 1.1 (Matching classification at every distinct pair).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/Tameness.kneser_tame_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/Tameness.kneser_tame_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Víctor Mijailovic; Mircea Petrache (2026). *Lin–Lu–Yau Curvature by Counting: Closed Formulas at Pairs of Vertices*. DOI: [10.48550/arXiv.2612.06772](https://doi.org/10.48550/arXiv.2612.06772). URL: <https://arxiv.org/html/2612.06772v1>.

*Commentary.*

For all natural n and k with 2k+1 ≤ n ≤ 3k−2, K(n,k) is tame at every distinct pair if and only if r = n−2k is 1, or r is 2 and k is incongruent to 3 modulo 4.

For the positive cases, each active class has a same-index edge. Permutations fixing the centers act transitively on each class, and equal opposite class sizes give a perfect matching by Hall's theorem. In the exceptional width-two case the overlap s is odd and k−s = s+1. All edges from class 1 of the minus layer go to the smaller class 0. For r ≥ 3 a disjoint pair has all edges from class r−1 of the zero layer going to the smaller class 1. Both deficits occur at actual distinct vertices.

**Theorem 1.2 (Matching and cover classification at every distinct pair).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/Tameness.kneser_stronglyTame_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/Tameness.kneser_stronglyTame_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Víctor Mijailovic; Mircea Petrache (2026). *Lin–Lu–Yau Curvature by Counting: Closed Formulas at Pairs of Vertices*. DOI: [10.48550/arXiv.2612.06772](https://doi.org/10.48550/arXiv.2612.06772). URL: <https://arxiv.org/html/2612.06772v1>.

*Commentary.*

For all natural n and k with 2k+1 ≤ n ≤ 3k−2, K(n,k) is strongly tame at every distinct pair if and only if r = n−2k is 1, or r is 2 and k is incongruent to 3 modulo 4. Definition 5.3 adds the existence of minimum vertex covers of the minus and one layer graphs whose union meets every mixed star–plus pair at distance d that has both endpoints outside their own zero layers. In the positive cases every mixed pair has a zero-layer endpoint, so the required minimum covers exist and satisfy the condition. In the excluded cases strong tameness would imply the failed matching condition.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/Tameness.kneser_stronglyTame_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/Tameness.kneser_tame_iff`
