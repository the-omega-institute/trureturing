# Clique degree forcing in finite abelian Cayley graphs

## Abstract

For every degree at least three, a clique gives a sharp order bound in finite abelian Cayley hosts.

**Theorem 1.1 (Sharp order bound and attainment).**

$$\forall d \in \mathbb{N},\; 3 \le d \Rightarrow (\operatorname{maxDegree}\left(K\right) = d - 1 \land (\forall A \in Type,\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Finite}\left(A\right)] \forall S \in \operatorname{Finset}\left(A\right),\; \operatorname{Admissible}\left(S\right) \Rightarrow \operatorname{card}\left(S\right) = d \Rightarrow \forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{Connected}\left(G\right) \Rightarrow \operatorname{IndEmb}\left(G, \operatorname{Cay}\left(A, S\right)\right) \Rightarrow \operatorname{IndEmb}\left(K, G\right) \Rightarrow \operatorname{card}\left(V\right) \le 2 \times d) \land (\exists S \in \operatorname{Finset}\left(P\right),\; \operatorname{Admissible}\left(S\right) \land \operatorname{card}\left(S\right) = d \land \operatorname{Connected}\left(\operatorname{Cay}\left(P, S\right)\right) \land \operatorname{Regular}\left(\operatorname{Cay}\left(P, S\right), d\right) \land \operatorname{IndEmb}\left(K, \operatorname{Cay}\left(P, S\right)\right) \land \operatorname{card}\left(P\right) = 2 \times d))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaCliqueDegree.result` (`✓ std3`). ∎

*Resolves.* `Problems/fokam-souop-bitjoka-2026-clique-degree-forcing` (proved) by `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaCliqueDegree.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fokam-souop-bitjoka-2026-clique-degree-forcing","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaCliqueDegree.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

Here K is the complete graph on d vertices, P is ZMod d × ZMod 2, and Cay(A,S) is the simple additive Cayley graph. Admissible(S) means that zero is excluded and the finite connection set is closed under negation. IndEmb denotes existence of an injection preserving and reflecting adjacency. These are the conditions in Definition 2.1. Its degree is the cardinality of S, which equals the degree at each vertex by translation.

Let C be the labels of the clique and B its difference set. Then B contains zero, has size at least d, and lies in S with zero adjoined. For a difference x in B, the clique and its translate by x both fit in a translate of B. Their intersection has at least d − 1 points. Two such intersections in C have a common point since 2(d − 1) > d. Subtracting the two corresponding clique labels yields closure of B under subtraction.

If B has size d + 1, all steps stay in B after translating the root to zero. Otherwise B has size d and the only generator outside B is an involution, so the steps stay in B and its translate by that involution. Connectedness places the embedding in a single component as in Lemma 2.3. The host may have other components.

The attaining host takes all nonzero horizontal generators and the vertical generator (0,1). Its zero layer is an induced clique. A horizontal step when needed and a vertical step when needed reach every vertex from zero. The host realizes order 2d, so the least excluded order in Problem 3 for K is 2d + 1. The bound concerns d at least three. At degree two the cycle on five vertices contains an induced edge. The separate question about levels above maximum degree plus two is outside this result.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaCliqueDegree.result`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree](SquareGridDegree.md)
