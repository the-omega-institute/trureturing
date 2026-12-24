# Feasible caterpillars and their rational scores

## Abstract

The caterpillar is formed by adjoining extra leaves to an end-alternating sequence of internal spine positions. At every feasible diameter it realizes the prescribed order, exact maximum degree and score.

**Theorem 1.1 (Realization of the published score).**

$$\operatorname{Tree}(C)\land \operatorname{order}(C)=n\land \operatorname{maxDegree}(C)=c+2\land \operatorname{diam}(C)=D\land \operatorname{index}(C)=\operatorname{publishedScore}(n,c,D)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarScore.canonical_at_feasible_diameter` (`✓ std3`). ∎

*Citation.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let n, c and D be natural numbers with c positive, n at least c+3, and D a feasible diameter. Here C is canonicalCaterpillar(n,c,D), and order counts its dependent vertex carrier. The vertex carrier counts one vertex per spine position and the specified leaves. The maximal internal count attains the leaf cap, and the endpoints are a diametral pair. Definition 4.1 gives the canonical caterpillar and Proposition 5.1 gives its inverse index in Equation (8), with the path term from Equation (7).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarScore.canonical_at_feasible_diameter`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/TreeContact](../../Distances/TreeContact.md)
- Dependency: [D5/S3/Combinatorics/Graph/Domination/LeeLiuThreeRowIntegerDomination](../../Domination/LeeLiuThreeRowIntegerDomination.md)
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer](LeafTransfer.md)
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/ScoreSums](ScoreSums.md)
- Dependency: [D5/S3/Combinatorics/Graph/PrincipalSpecialization/BinghamCaterpillarPs3Family](../../PrincipalSpecialization/BinghamCaterpillarPs3Family.md)
