# Optimal bounded allocation along an ordered spine

## Abstract

With positive ordered eccentricities, the score is maximized by filling positions to capacity, leaving at most one partial position.

**Theorem 1.1 (The canonical upper bound).**

$$\operatorname{score}(e,k)\le \operatorname{score}(e,\operatorname{canonical}(c,K))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation.score_le_canonical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let m, c and K be natural numbers, e a positive antitone rational vector on Fin m, and k a natural vector on Fin m with every entry at most c and sum K. The same parameters apply to the equality theorem. If two positions are partially filled, strict discrete convexity gives a transfer that improves one direction. An exchange puts higher counts at larger eccentricities. These operations establish the upper bound for every allocation satisfying the common leaf budget and cap.

**Theorem 1.2 (The equality conditions).**

$$\operatorname{score}(e,k)=\operatorname{score}(e,\operatorname{canonical}(c,K))\Leftrightarrow \operatorname{Concentrated}(c,k)\land \operatorname{RespectsEccentricity}(e,k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation.score_eq_canonical_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Equality is characterized by concentration and by respecting strict comparisons between eccentricities. Equal eccentricities allow permutations, which are resolved at the level of the caterpillar spine.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation.score_eq_canonical_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation.score_le_canonical`
