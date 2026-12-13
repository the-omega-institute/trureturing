# Alghafri–Dossou-Olory Conjecture 1

## Abstract

The least connected induced set count at fixed order and cut count is the least chain score. All minimizing graphs are represented by the chains attaining it.

**Theorem 1.1 (The minimum and every equality case).**

$$\forall (n : \mathbb{N}), \forall (c : \mathbb{N}), 3\leq n\implies 1\leq c\implies c\leq n-2\implies \exists (m : \mathbb{N}), \operatorname{IsLeast}\left(\operatorname{orderedChainScores}\left(n, c\right), m\right) \land \operatorname{IsLeast}\left(\operatorname{connectedGraphScores}\left(n, c\right), m\right) \land (\forall (V : Type), [\operatorname{Finite}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \operatorname{Connected}\left(G\right)\implies \operatorname{NatCard}\left(V\right)=n\implies \operatorname{cutCount}\left(G\right)=c\implies (\operatorname{connectedSetCount}\left(G\right)=m\iff \exists (p : \mathbb{N}), \exists (q : \mathbb{N}), 1\leq p \land p\leq q \land p+q+c=n \land \operatorname{connectedSetCount}\left(\operatorname{chain}\left(p, c-1, q\right)\right)=m \land \operatorname{Nonempty}\left(\operatorname{GraphIso}\left(G, \operatorname{chain}\left(p, c-1, q\right)\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1.conjecture_one` (`✓ std3`). ∎

*Resolves.* `Problems/alghafri-dossou-olory-2026-cut-vertex-chains` (proved) by `D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1.conjecture_one`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alghafri-dossou-olory-2026-cut-vertex-chains","declaration_gid":"D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1.conjecture_one","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

The objective N counts nonempty vertex sets whose induced graph is connected. The graph score set contains the scores of all finite simple connected graphs of order n with c vertices whose deletion disconnects the graph. The chain score set is formed from the ordered pairs in the statement. The two IsLeast clauses express membership and a lower bound in each score set.

The paper's endpoint orders are p + 1 and q + 1. The rooted gadget of order two is an edge. At order three it is two edges with the root at their common endpoint. For orders at least four it is a cycle. The roots attach to the ends of the path on c vertices, with one shared root when c = 1. Equation (1) is the score of this graph, with l = c − 1 in the Lean chain parameters formula.

Every admissible chain belongs to the unrestricted class. The minimum exists by well-ordering the attainable natural scores. For one cut the rooted-block inequalities classify equality. For two cuts the middle block and both end flowers give a direct comparison. With at least three cuts, strict replacements at deepest obstructions leave a path of cuts with flowers only at its endpoints. Rooted flower equality gives the two gadgets. Every equality graph therefore admits an isomorphism to an ordered chain with the least score, and an isomorphism to any such chain preserves the count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1.conjecture_one`
