# Rainbow total domination and twice the domination number

## Abstract

A finite simple graph with five colors refutes Question 1 on rainbow total domination.

**Definition 1.1 (Section 4, Question 1).**

$$claim \iff (\forall V: Type, [\operatorname{Fintype}\left(V\right)], G: \operatorname{SimpleGraph}\left(V\right), k: \mathbb{Z}, 5 \le k \Rightarrow 2 \cdot \operatorname{dominationNumber}\left(G\right) \le \operatorname{rainbowTotalNumber}\left(G, \operatorname{toNat}\left(k\right)\right))$$

*Formalization.* `D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.claim` (`✓ std3`).

*Citation.* Rija Erveš, Tadeja Kraner Šumenjak and Aleksandra Tepeh (2026). *On k-Rainbow Total Domination and a Related Conjecture*. DOI: [10.1007/s40840-026-02060-2](https://doi.org/10.1007/s40840-026-02060-2). URL: <https://link.springer.com/article/10.1007/s40840-026-02060-2>.

*Commentary.*

“Is it true that for every graph G and every integer k ≥ 5 we have γₖᵣₜ(G) ≥ 2γ(G)?” Here G is a finite simple graph. The formula uses the natural number k.toNat for the number of colors, which agrees with k when k ≥ 5.

The domination number is the least size of a vertex set that has a neighbor at every vertex outside it. The weight of a labeling is the sum of its label sizes. An empty label must see every color on a neighbor, and a singleton label must see its color on a neighbor. Labels of size at least two impose no further constraint. When k ≥ 5, assigning both colors 0 and 1 to every vertex gives a feasible labeling. The set of feasible weights is therefore a nonempty set of natural numbers, so its infimum is attained and equals the minimum.

**Theorem 1.2 (Question 1 is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/erves-2026-rainbow-total-domination-q1` (refuted) by `D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"erves-2026-rainbow-total-domination-q1","declaration_gid":"D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rija Erveš, Tadeja Kraner Šumenjak and Aleksandra Tepeh (2026). *On k-Rainbow Total Domination and a Related Conjecture*. DOI: [10.1007/s40840-026-02060-2](https://doi.org/10.1007/s40840-026-02060-2). URL: <https://link.springer.com/article/10.1007/s40840-026-02060-2>.

*Commentary.*

Take an adjacent pair for each binary word p of length zero through four and a leaf vertex for each binary word x of length five. The leaf x is adjacent to endpoint b of pair p precisely when pb is a prefix of x. These and the pair edges give the full graph.

Give both endpoints of each pair the singleton color indexed by the length of its prefix and give each leaf the empty label. Each leaf sees one endpoint at each of the five depths, and each singleton sees its color at its partner. The 31 pairs give total weight 62.

If a dominating set selects a positive number t of leaves, each pair with neither endpoint selected needs a selected leaf in each child subtree. The trie of the selected leaves has at most t minus one such branch nodes, so the set has at least 32 vertices. If it selects no leaves and has size at most 31, it must select one endpoint per pair. Following the unselected endpoint at each depth yields an undominated leaf.

Thus the five-color minimum is at most 62, while twice the domination number is at least 64.

## References

- Truth anchor: `D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.claim`
- Truth anchor: `D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.result`
- Dependency: [D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination](GraphCoverDomination.md)
