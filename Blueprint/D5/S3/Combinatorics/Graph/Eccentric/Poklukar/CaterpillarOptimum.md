# Fixed-diameter optima up to reflection

## Abstract

The canonical caterpillar maximizes the inverse index at fixed spine length and budget. Equality gives the canonical graph up to reflection.

**Theorem 1.1 (Fixed-diameter score comparison).**

$$\operatorname{index}(G(k))\le \operatorname{index}(\operatorname{canonicalGraph}(m,c,K))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarOptimum.allocation_score_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let m, c and K be natural numbers and k a natural vector on Fin m with entries at most c and sum K. G(k) is the caterpillar with internal counts k and empty endpoint fibers. Order the internal positions by eccentricity and apply the bounded allocation theorem.

**Theorem 1.2 (Equality gives a canonical caterpillar).**

$$G(k)\sim \operatorname{canonicalGraph}(m,c,K)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarOptimum.canonical_iso_of_score_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Under the same allocation hypotheses, additionally assume c is positive and the two indices compared in the upper bound are equal. The graph isomorphism is a nonempty type. Strict exchange and concentration determine the full and empty depth pairs. A possible partial pair accounts for the choice of orientation. Reflection of the spine gives the graph isomorphism for the other orientation.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarOptimum.allocation_score_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarOptimum.canonical_iso_of_score_eq`
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarModel](CaterpillarModel.md)
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation](LeafAllocation.md)
