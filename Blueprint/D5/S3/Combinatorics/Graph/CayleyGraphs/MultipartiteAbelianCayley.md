# Least abelian Cayley host of a complete multipartite graph

## Abstract

A complete multipartite graph has least induced abelian Cayley host order equal to the number of parts times the largest part size.

**Definition 1.1 (Largest part size).**

$$\forall k \in \mathbb{N},\; \forall a \in (\operatorname{Fin}\left(k\right) \to \mathbb{N}),\; \operatorname{maxPartSize}\left(a\right) = \operatorname{sup}_{i \in \operatorname{Fin}\left(k\right)} \operatorname{a}\left(i\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.maxPartSize` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Induced Embeddings of Graphs into Abelian Cayley Graphs*. DOI: [10.48550/arXiv.2609.01486](https://doi.org/10.48550/arXiv.2609.01486). URL: <https://arxiv.org/abs/2609.01486v2>.

*Commentary.*

The finite supremum is attained by a part when there is at least one part.

**Theorem 1.2 (Exact minimum and cyclic attainment).**

$$\forall k \in \mathbb{N},\; \forall a \in (\operatorname{Fin}\left(k\right) \to \mathbb{N}),\; 0 < k \Rightarrow (\forall i \in \operatorname{Fin}\left(k\right),\; 0 < \operatorname{a}\left(i\right)) \Rightarrow (\operatorname{card}\left(\operatorname{ZMod}\left(k \times \operatorname{maxPartSize}\left(a\right)\right)\right) = k \times \operatorname{maxPartSize}\left(a\right)) \land (\exists S \in \operatorname{Set}\left(\operatorname{ZMod}\left(k \times \operatorname{maxPartSize}\left(a\right)\right)\right),\; \operatorname{Admissible}\left(\operatorname{ZMod}\left(k \times \operatorname{maxPartSize}\left(a\right)\right), S\right) \land \operatorname{IndEmb}\left(a, \operatorname{ZMod}\left(k \times \operatorname{maxPartSize}\left(a\right)\right), S\right)) \land (\forall A \in Type,\; [\operatorname{Fintype}\left(A\right)] [\operatorname{AddCommGroup}\left(A\right)] \forall S \in \operatorname{Set}\left(A\right),\; \operatorname{Admissible}\left(A, S\right) \Rightarrow \operatorname{IndEmb}\left(a, A, S\right) \Rightarrow k \times \operatorname{maxPartSize}\left(a\right) \le \operatorname{card}\left(A\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.result` (`✓ std3`). ∎

*Resolves.* `Problems/fokam-souop-bitjoka-2026-multipartite-abelian-cayley` (proved) by `D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fokam-souop-bitjoka-2026-multipartite-abelian-cayley","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Induced Embeddings of Graphs into Abelian Cayley Graphs*. DOI: [10.48550/arXiv.2609.01486](https://doi.org/10.48550/arXiv.2609.01486). URL: <https://arxiv.org/abs/2609.01486v2>.

*Commentary.*

For a host group A and a subset S, Admissible means that S omits zero and is closed under negation. IndEmb means there is an injective map from the sigma type of the parts to A such that a pair has distinct part indices exactly when its images are adjacent in the Cayley graph with connection set S.

Choose a vertex in each part to form a clique, and take the independent set given by a largest part. A collision of two sums of their images would equate a clique difference with an independent-set difference unless the clique summands coincide. Cancellation then identifies the independent-set summands.

In the cyclic host, a vertex with part index i and within-part index r receives the residue of i + kr. The representative is in the range from zero to one less than the host order. Quotient and remainder on division by k recover its indices. The connection set is the complement of the kernel of reduction modulo k. Adjacency is therefore equivalent to having different part indices.

For one part the connection set is empty. For equal-size parts every residue is used. The three parts of sizes 1, 1 and 5 require order 15.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.maxPartSize`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.result`
- Dependency: [D5/S3/Combinatorics/Graph/Products/CayleyIndependence](../Products/CayleyIndependence.md)
