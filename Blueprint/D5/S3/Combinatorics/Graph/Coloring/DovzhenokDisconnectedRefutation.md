# Totally colored disconnected patterns

## Abstract

A two-edge totally colored pattern refutes the disconnected-pattern existence condition.

**Definition 1.1 (Total colorings).**

$$\forall (C: \operatorname{Type}), \forall (V: \operatorname{Type}), \operatorname{TotalGraph}\left(C, V\right) = \{\operatorname{graph}: \operatorname{SimpleGraph}\left(V\right), \operatorname{vertexColor}: V \to C, \operatorname{edgeColor}: \operatorname{Sym2}\left(V\right) \to C\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.TotalGraph` (`✓ std3`).

*Citation.* Tatiana Dovzhenok (2026). *Totally colored (F, φ)-irregular graphs*. DOI: [10.48550/arXiv.2612.05704](https://doi.org/10.48550/arXiv.2612.05704). URL: <https://arxiv.org/abs/2612.05704v1>.

*Commentary.*

The graph is simple and undirected. Its arbitrary vertex and edge colorings share the palette C. The edge-color function is defined on unordered vertex pairs and used only on pairs that are edges.

**Definition 1.2 (Color preservation).**

$$\forall (C: \operatorname{Type}), \forall (W: \operatorname{Type}), \forall (V: \operatorname{Type}), \forall (F: \operatorname{TotalGraph}\left(C, W\right)), \forall (G: \operatorname{TotalGraph}\left(C, V\right)), \forall (f: \operatorname{SimpleGraph}.\operatorname{Copy}\left(F.\operatorname{graph}, G.\operatorname{graph}\right)), \operatorname{PreservesColors}\left(f\right) \Leftrightarrow \left((\forall x, G.\operatorname{vertexColor}\left(f\left(x\right)\right) = F.\operatorname{vertexColor}\left(x\right)) \land (\forall x y, F.\operatorname{graph}.\operatorname{Adj}\left(x, y\right) \Rightarrow G.\operatorname{edgeColor}\left(s(f\left(x\right), f\left(y\right))\right) = F.\operatorname{edgeColor}\left(s(x, y)\right))\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.PreservesColors` (`✓ std3`).

*Citation.* Tatiana Dovzhenok (2026). *Totally colored (F, φ)-irregular graphs*. DOI: [10.48550/arXiv.2612.05704](https://doi.org/10.48550/arXiv.2612.05704). URL: <https://arxiv.org/abs/2612.05704v1>.

*Commentary.*

The injective graph homomorphism preserves the color of every pattern vertex and every pattern edge.

**Definition 1.3 (Color-isomorphic subgraphs).**

$$\forall (C: \operatorname{Type}), \forall (W: \operatorname{Type}), \forall (V: \operatorname{Type}), \forall (F: \operatorname{TotalGraph}\left(C, W\right)), \forall (G: \operatorname{TotalGraph}\left(C, V\right)), \forall (S: G.\operatorname{graph}.\operatorname{Subgraph}), \operatorname{IsCopy}\left(F, G, S\right) \Leftrightarrow \exists (e: \operatorname{SimpleGraph}.\operatorname{Iso}\left(F.\operatorname{graph}, S.\operatorname{coe}\right)), (\forall x, G.\operatorname{vertexColor}\left(e\left(x\right).\operatorname{val}\right) = F.\operatorname{vertexColor}\left(x\right)) \land (\forall x y, F.\operatorname{graph}.\operatorname{Adj}\left(x, y\right) \Rightarrow G.\operatorname{edgeColor}\left(s(e\left(x\right).\operatorname{val}, e\left(y\right).\operatorname{val})\right) = F.\operatorname{edgeColor}\left(s(x, y)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.IsCopy` (`✓ std3`).

*Citation.* Tatiana Dovzhenok (2026). *Totally colored (F, φ)-irregular graphs*. DOI: [10.48550/arXiv.2612.05704](https://doi.org/10.48550/arXiv.2612.05704). URL: <https://arxiv.org/abs/2612.05704v1>.

*Commentary.*

The graph isomorphism has the pattern as domain and the selected host subgraph as codomain. The codomain colors are inherited from the host. The subgraph can omit edges between its selected vertices.

**Definition 1.4 (Pattern degree).**

$$\forall (C: \operatorname{Type}), \forall (W: \operatorname{Type}), \forall (V: \operatorname{Type}), \forall (F: \operatorname{TotalGraph}\left(C, W\right)), \forall (G: \operatorname{TotalGraph}\left(C, V\right)), \forall (x: V), \operatorname{copyDegree}\left(F, G, x\right) = \operatorname{Nat}.\operatorname{card}\left(\{S: G.\operatorname{graph}.\operatorname{Subgraph} \mid (\operatorname{IsCopy}\left(F, G, S\right)) \land (x \in S.\operatorname{verts})\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.copyDegree` (`✓ std3`).

*Citation.* Tatiana Dovzhenok (2026). *Totally colored (F, φ)-irregular graphs*. DOI: [10.48550/arXiv.2612.05704](https://doi.org/10.48550/arXiv.2612.05704). URL: <https://arxiv.org/abs/2612.05704v1>.

*Commentary.*

Take the cardinality of the subtype of host subgraphs that contain v and are color-isomorphic to the pattern. Each subgraph contributes once even when several isomorphisms have the same image.

**Definition 1.5 (Color-preserving isomorphism).**

$$\forall (C: \operatorname{Type}), \forall (W: \operatorname{Type}), \forall (V: \operatorname{Type}), \forall (F: \operatorname{TotalGraph}\left(C, W\right)), \forall (G: \operatorname{TotalGraph}\left(C, V\right)), \operatorname{ColorIso}\left(F, G\right) \Leftrightarrow \exists (e: \operatorname{SimpleGraph}.\operatorname{Iso}\left(F.\operatorname{graph}, G.\operatorname{graph}\right)), \operatorname{PreservesColors}\left(e.\operatorname{toCopy}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.ColorIso` (`✓ std3`).

*Citation.* Tatiana Dovzhenok (2026). *Totally colored (F, φ)-irregular graphs*. DOI: [10.48550/arXiv.2612.05704](https://doi.org/10.48550/arXiv.2612.05704). URL: <https://arxiv.org/abs/2612.05704v1>.

*Commentary.*

The graph isomorphism preserves both vertex and edge colors.

**Definition 1.6 (Universal existence condition).**

$$\operatorname{claim} \Leftrightarrow \forall (C: \operatorname{Type}), [\operatorname{Nonempty}\left(C\right)] \forall (W: \operatorname{Type}), [\operatorname{Fintype}\left(W\right)] \forall (F: \operatorname{TotalGraph}\left(C, W\right)), 3 \leq \operatorname{Fintype}.\operatorname{card}\left(W\right) \Rightarrow \left(\left(\neg F.\operatorname{graph}.\operatorname{Connected}\right) \Rightarrow \left(2 \leq \operatorname{Nat}.\operatorname{card}\left(F.\operatorname{graph}.\operatorname{edgeSet}\right) \Rightarrow \exists (G: \mathbb{N} \to \Sigma n: \mathbb{N}, \operatorname{TotalGraph}\left(C, \operatorname{Fin}\left(n\right)\right)), (\forall (i: \mathbb{N}), \operatorname{Function}.\operatorname{Injective}\left(\operatorname{copyDegree}\left(F, G\left(i\right).\operatorname{snd}\right)\right)) \land (\operatorname{Pairwise}\left(\Lambda i j \mapsto \neg \operatorname{ColorIso}\left(G\left(i\right).\operatorname{snd}, G\left(j\right).\operatorname{snd}\right)\right))\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.claim` (`✓ std3`).

*Citation.* Tatiana Dovzhenok (2026). *Totally colored (F, φ)-irregular graphs*. DOI: [10.48550/arXiv.2612.05704](https://doi.org/10.48550/arXiv.2612.05704). URL: <https://arxiv.org/abs/2612.05704v1>.

*Commentary.*

For every common nonempty palette and every fixed finite totally colored simple undirected pattern of order at least three that is disconnected and has at least two edges, the question asks whether an infinite sequence of pairwise nonisomorphic irregular hosts exists. Each host is labeled by Fin of its vertex count. Irregularity is injectivity of the pattern degree on the host vertices.

**Theorem 1.7 (The universal condition is false).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/dovzhenok-2026-problem-1-2` (refuted) by `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dovzhenok-2026-problem-1-2","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok (2026). *Totally colored (F, φ)-irregular graphs*. DOI: [10.48550/arXiv.2612.05704](https://doi.org/10.48550/arXiv.2612.05704). URL: <https://arxiv.org/abs/2612.05704v1>.

*Commentary.*

Use the disjoint union of two edges, one with red vertices and one with blue vertices, and color both edges red. A qualifying subgraph is uniquely the union of a red edge on red vertices and a red edge on blue vertices. If such a pair exists, the red vertex class has at least two vertices. Its simple degrees have a repetition, since injectivity would force both an isolated and a universal vertex. Multiplying two equal red-class degrees by the number of blue-class edges gives equal pattern degrees. If no pair exists, every pattern degree is zero. Thus an irregular host has at most one vertex. The empty graph and the two colors of singleton graphs give only three color-isomorphism types.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.ColorIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.IsCopy`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.PreservesColors`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.TotalGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.copyDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.result`
