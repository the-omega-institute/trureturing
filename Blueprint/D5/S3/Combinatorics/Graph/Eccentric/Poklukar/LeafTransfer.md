# Strict index gain by transferring leaves

## Abstract

A transfer to a diametral endpoint preserves the tree and exact maximum degree while strictly increasing the inverse index when a nonleaf lies off the diametral path.

**Theorem 1.1 (Improvement at exact maximum degree).**

$$\exists H\in \operatorname{Graph}(V),\operatorname{Tree}(H)\land \operatorname{maxDegree}(H)=\operatorname{maxDegree}(T)\land \operatorname{index}(T)<\operatorname{index}(H)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer.exists_tree_maxDegree_eq_and_score_lt_of_off_diametral_nonleaf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let T be a tree on a finite carrier V with a simple path P between vertices at distance diam(T). Assume there is a vertex outside P of degree greater than one. Graph(V) denotes simple graphs on V. Choose a farthest nonleaf off the path. Move its pendant neighbors to a suitable endpoint. The surviving distances stay fixed, and the degree swap preserves the maximum degree. The local contribution gain and the lower bounds for every other contribution give a strict global gain.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer.exists_tree_maxDegree_eq_and_score_lt_of_off_diametral_nonleaf`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/TreeContact](../../Distances/TreeContact.md)
