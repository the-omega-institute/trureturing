# All maximizing diameters of trees of exact prescribed maximum degree

## Abstract

For each order and exact maximum degree in the source range, the maximizing tree diameters are exactly the best-scoring candidates obtained by rounding the vertices of residue-class quadratics.

**Theorem 1.1 (The complete set of maximizing diameters).**

$$(\exists T\in \operatorname{Graph}(\operatorname{Fin}(n)),\operatorname{Tree}(T)\land \operatorname{maxDegree}(T)=\Delta \land \operatorname{diam}(T)=d\land \operatorname{IsMaximizer}(T))\Leftrightarrow d\in \operatorname{Candidates}(n,c)\land (\forall e\in \operatorname{Candidates}(n,c),\operatorname{score}(n,c,e)\le \operatorname{score}(n,c,d))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.maximizing_diameter_iff` (`✓ std3`). ∎

*Resolves.* `Problems/poklukar-2026-inverse-eccentricity-maximizing-diameters` (proved) by `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.maximizing_diameter_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"poklukar-2026-inverse-eccentricity-maximizing-diameters","declaration_gid":"D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.maximizing_diameter_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let n and Δ be natural numbers with 4 ≤ Δ ≤ n−1 and let d be any integer. Put c = Δ−2. Graph(Fin(n)) is the set of simple graphs on Fin n. IsMaximizer compares the inverse index with that of every tree on the same carrier of the same exact maximum degree. Natural diameters are cast to integers. Section 7 asks for an explicit classification in the exact-degree range from four through one less than the order. Set c to the degree minus two. At a feasible diameter d, there are n−1−d extra leaves, at least c and at most c(d−1). Every tree maximizer has a canonical caterpillar model. At each candidate the theorem compares the exact rational score with every other candidate and retains equality. Each winning diameter is realized by an actual maximizing tree on Fin n. The 2(Δ−2) residue classes contribute at most two diameters each, so at most 4(Δ−2) distinct candidate scores suffice to find all winners.

**Theorem 1.2 (Classification of maximizing trees on any finite carrier).**

$$\operatorname{IsMaximizer}(T)\Leftrightarrow T\sim \operatorname{canonicalCaterpillar}(n,c,\operatorname{diam}(T))\land \operatorname{diam}(T)\in \operatorname{Candidates}(n,c)\land (\forall e\in \operatorname{Candidates}(n,c),\operatorname{score}(n,c,e)\le \operatorname{score}(n,c,\operatorname{diam}(T)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.maximizer_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let T be any tree on a finite carrier of order n with exact maximum degree Δ, where 4 ≤ Δ ≤ n−1 and c = Δ−2. The symbol for graph isomorphism denotes existence of an isomorphism. The candidate comparison uses the integer cast of the diameter. The inverse index sums eccentricity divided by degree over all vertices. The strict transfer theorem and the fixed-diameter equality classification give a canonical caterpillar up to graph isomorphism. The candidate comparison then determines exactly which canonical caterpillars maximize the index.

**Theorem 1.3 (Existence and the winning index).**

$$\exists T\in \operatorname{Graph}(\operatorname{Fin}(n)),\operatorname{Tree}(T)\land \operatorname{maxDegree}(T)=\Delta \land \operatorname{IsMaximizer}(T)\land \operatorname{MaximizesScore}(n,c,\operatorname{diam}(T))\land \operatorname{index}(T)=\operatorname{score}(n,c,\operatorname{diam}(T))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.exists_maximizer_with_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

For all natural n and Δ with 4 ≤ Δ ≤ n−1, put c = Δ−2. MaximizesScore compares with all feasible diameters. The feasible endpoint yields a tree of the required order and exact maximum degree. A maximum exists in the finite class on Fin n. Its index equals the published score at its diameter.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.exists_maximizer_with_score`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.maximizer_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.maximizing_diameter_iff`
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarOptimum](CaterpillarOptimum.md)
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates](DiameterCandidates.md)
