# Independence-polynomial uniqueness for antiregular hypergraphs

## Abstract

An antiregular 3-hypergraph and a non-isomorphic T2-threshold hypergraph share an independence polynomial.

**Definition 1.1 (Antiregular building strings).**

$$\forall (k: \mathbb{N}), \forall (V: \operatorname{Type} u) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)], \forall (A: \operatorname{KHypergraph}\left(k, V\right)), \operatorname{IsAntiregular}\left(A\right) \Leftrightarrow (\exists (n: \mathbb{N}), \exists (f: \operatorname{Equiv}\left(\operatorname{Fin}\left(n\right), V\right)), \exists (b: \operatorname{Bool}), 0 < n \land (\forall (S: \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right)), (\operatorname{card}\left(S\right) = k) \Rightarrow (\operatorname{Finset}.\operatorname{map}\left(f.\operatorname{toEmbedding}, S\right) \in A.\operatorname{edges} \Leftrightarrow (\exists (i: \operatorname{Fin}\left(n\right)), i \in S \land \left((\forall (j: \operatorname{Fin}\left(n\right)), (j \in S) \Rightarrow (j \le i)) \land \left(\operatorname{Nat}.\operatorname{sub}\left(k, 1\right) \le i.\operatorname{val} \land \operatorname{Nat}.\operatorname{mod}\left(\operatorname{Nat}.\operatorname{sub}\left(i.\operatorname{val}, \operatorname{Nat}.\operatorname{sub}\left(k, 1\right)\right), 2\right) = \operatorname{ite}\left(b = \operatorname{true}, 0, 1\right)\right)\right)))))$$

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.IsAntiregular` (`✓ std3`).

*Citation.* Erchuan Zhang (2023). *On the Independence Polynomial and Threshold of an Antiregular k-Hypergraph*. DOI: [10.1016/j.dam.2025.07.017](https://doi.org/10.1016/j.dam.2025.07.017). URL: <https://arxiv.org/abs/2303.01024v1>.

*Commentary.*

Definition 1.1 and Equation (5) of Zhang's arXiv v1 introduce vertices in order. The first k minus one bits are zero. Both bit choices are allowed at the next position, and the bits then alternate. A zero adds an isolated vertex. A one adds every k-subset consisting of that vertex and k minus one earlier vertices. The order f transports the index subsets to the vertex set. The membership test uses the greatest index in the subset, so it determines the entire edge set.

**Definition 1.2 (The positive answer within the T2 class).**

$$\operatorname{claim} \Leftrightarrow (\forall (k: \mathbb{N}) (V: \operatorname{Type}) (W: \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{Fintype}\left(W\right)] [\operatorname{DecidableEq}\left(W\right)], \forall (A: \operatorname{KHypergraph}\left(k, V\right)), \forall (H: \operatorname{KHypergraph}\left(k, W\right)), (3 \le k) \Rightarrow ((\operatorname{IsAntiregular}\left(A\right)) \Rightarrow ((\operatorname{IsT2Threshold}\left(A\right)) \Rightarrow ((\operatorname{IsT2Threshold}\left(H\right)) \Rightarrow ((\operatorname{indepPoly}\left(A\right) = \operatorname{indepPoly}\left(H\right)) \Rightarrow (\operatorname{Isomorphic}\left(A, H\right)))))))$$

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Erchuan Zhang (2023). *On the Independence Polynomial and Threshold of an Antiregular k-Hypergraph*. DOI: [10.1016/j.dam.2025.07.017](https://doi.org/10.1016/j.dam.2025.07.017). URL: <https://arxiv.org/abs/2303.01024v1>.

*Commentary.*

Section 4 immediately before Example 3 asks whether the independence polynomials of antiregular k-hypergraphs determine them within the T2-threshold class. Section 5 repeats the question. The two T2 hypotheses each use their own real labels and strict threshold as in Definition 4.1(T2). Theorem 4.3 gives T2 for the antiregular class. Equation (8) counts the independent subsets by size, including the empty set. An isomorphism is a vertex bijection carrying the entire edge set onto the other edge set.

**Theorem 1.3 (A five-vertex counterexample).**

$$\neg (\forall (k: \mathbb{N}) (V: \operatorname{Type}) (W: \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{Fintype}\left(W\right)] [\operatorname{DecidableEq}\left(W\right)], \forall (A: \operatorname{KHypergraph}\left(k, V\right)), \forall (H: \operatorname{KHypergraph}\left(k, W\right)), (3 \le k) \Rightarrow ((\operatorname{IsAntiregular}\left(A\right)) \Rightarrow ((\operatorname{IsT2Threshold}\left(A\right)) \Rightarrow ((\operatorname{IsT2Threshold}\left(H\right)) \Rightarrow ((\operatorname{indepPoly}\left(A\right) = \operatorname{indepPoly}\left(H\right)) \Rightarrow (\operatorname{Isomorphic}\left(A, H\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/zhang-2026-antiregular-hypergraph-independence-polynomial` (refuted) by `D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"zhang-2026-antiregular-hypergraph-independence-polynomial","declaration_gid":"D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Erchuan Zhang (2023). *On the Independence Polynomial and Threshold of an Antiregular k-Hypergraph*. DOI: [10.1016/j.dam.2025.07.017](https://doi.org/10.1016/j.dam.2025.07.017). URL: <https://arxiv.org/abs/2303.01024v1>.

*Commentary.*

For k equal to three, introduce the vertices in order (3,1,2,0,4) with bits 00101. The bit at vertex 2 adds {1,2,3}, and the bit at vertex 4 adds every triple through vertex 4. This gives K5, which omits triples 012, 013 and 023. Its partner H5 omits 012, 013 and 014. In vertex order (0,1,2,3,4), use labels (0,1,1,1,3) with threshold 2 for K5 and labels (0,0,1,1,1) with threshold 1 for H5. The label sums exceed their thresholds exactly on the respective edge triples. Each hypergraph has the empty set, five singletons, ten pairs and three triples as independent sets. H5 has a vertex of degree five, whereas the degrees of K5 are 3, 4, 4, 4 and 6. Isomorphisms preserve these degrees.

## References

- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.IsAntiregular`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.result`
- Dependency: [D5/S3/Combinatorics/Hypergraphs/ZhangThresholdIndependenceRefutation](ZhangThresholdIndependenceRefutation.md)
