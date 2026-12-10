# Controlled transport and Kneser tameness

## Abstract

The controlled-transport classifications for Question 9.1.

At distinct reachable centers, the three tagged layer graphs have edges at distances d−1, d, and d+1, where d is the distance between the centers. Definition 4.2 assigns nonnegative real weights to the edges of each layer. In either orientation, the marginal on one side is exactly the reciprocal degree of its center and the marginal on the other side is at least the reciprocal degree of its own center.

Definition 5.1 also requires balanced layer sizes and equal degrees. In the finite reachable setting, the common degree is positive. Total mass forces the weak marginals to be exact. Comparing the mass sent by a subset with the mass received by its neighborhood gives Hall's inequality. Conversely, a perfect matching balances the layer and carries the reciprocal degree on each matching edge. This proves the equivalence in Lemma 5.2 used to apply the Kneser matching classifications.

**Theorem 1.1 (Controlled tameness at every distinct pair).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceTame_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceTame_iff` (`✓ std3`). ∎

*Resolves.* `Problems/mijailovic-petrache-2026-kneser-tameness` (proved) by `D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceTame_iff` and `D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceStronglyTame_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mijailovic-petrache-2026-kneser-tameness","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceTame_iff","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mijailovic-petrache-2026-kneser-tameness","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceStronglyTame_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Víctor Mijailovic; Mircea Petrache (2026). *Lin–Lu–Yau Curvature by Counting: Closed Formulas at Pairs of Vertices*. DOI: [10.48550/arXiv.2612.06772](https://doi.org/10.48550/arXiv.2612.06772). URL: <https://arxiv.org/html/2612.06772v1>.

*Commentary.*

For 2k+1 ≤ n ≤ 3k−2, the disjointness graph on the k-element subsets of Fin n satisfies Definition 5.1 at every distinct pair exactly when r = n−2k equals 1, or r equals 2 and k is incongruent to 3 modulo 4.

**Theorem 1.2 (Strong tameness at every distinct pair).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceStronglyTame_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceStronglyTame_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Víctor Mijailovic; Mircea Petrache (2026). *Lin–Lu–Yau Curvature by Counting: Closed Formulas at Pairs of Vertices*. DOI: [10.48550/arXiv.2612.06772](https://doi.org/10.48550/arXiv.2612.06772). URL: <https://arxiv.org/html/2612.06772v1>.

*Commentary.*

Definition 5.3 additionally requires minimum vertex covers of the minus and one layer graphs whose tagged union meets every mixed pair with both endpoints outside their respective zero layers. The same parameter criterion classifies this stronger property at every distinct pair.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceStronglyTame_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceTame_iff`
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/Tameness](Tameness.md)
