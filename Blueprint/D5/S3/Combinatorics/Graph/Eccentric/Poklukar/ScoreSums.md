# Eccentricity sums for the end-alternating order

## Abstract

Pairing the positions at each depth from the spine ends gives an exact rational formula for the sum of the top ranked eccentricities. The shared scoreCorrection takes the integral cap, quotient, remainder and diameter and gives the full groups and remainder contributions using the rational floor and ceiling in Equation (8).

**Theorem 1.1 (Closed form of the canonical score sum).**

$$\operatorname{score}(E,\operatorname{canonical}(c,K))=\operatorname{sumE}(m)/2+K+A(c)\cdot (q\cdot D-\operatorname{floor}((q+1)^{2}/4))+A(r)\cdot E(q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/ScoreSums.canonical_score_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let D, c, K and m be natural numbers with c positive and K at most m times c. Write q and r for the natural quotient and remainder of K by c. E(i) is the ranked eccentricity at i, sumE(m) sums it over the first m ranks, and A is attachmentCoeff. Separate the positions into full, partial and empty positions. The ranked sum gives the contribution of the full positions and the next rank supplies the contribution of the remainder. The remainder term vanishes when the budget is divisible by the capacity.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/ScoreSums.canonical_score_sum`
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation](LeafAllocation.md)
