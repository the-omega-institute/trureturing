# The convex obstruction in Yan, Xie, Huang and Xu’s Problem 5.2

## Abstract

Finite connected induced K₂,₄-free graphs with a medico vertex and a non-medico vertex contain a convex induced obstruction.

**Theorem 1.1 (Finite-set labels from a Boolean cube embedding).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_finset_labelling_of_medico`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_finset_labelling_of_medico` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite connected simple graph with a medico vertex and no induced K₂,₃, each vertex can be labelled injectively by a subset of a common finite coordinate set. Take the true coordinates of its Boolean cube image. The distance between two vertices is the cardinality of the symmetric difference of their labels.

**Definition 1.2 (The punctured Boolean 3-cube).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanResolution.puncturedCube3`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/YanResolution.puncturedCube3` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the induced subgraph on all nonzero Boolean words of length three. The paper's illustration deletes the all-one word. Complementing all three bits identifies the two induced graphs.

**Theorem 1.3 (A convex induced punctured cube across a change of root).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_convex_punctured_cube`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_convex_punctured_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose an injective labelling by finite sets in a coordinate type with decidable equality identifies graph distances with symmetric-difference cardinalities. If two adjacent roots have opposite quadrangle status, their punctured face yields an induced graph embedding of the punctured Boolean 3-cube. Enumerate the three varying coordinates and translate the offsets by symmetric difference with the missing offset. This sends the zero word to the missing offset and preserves all Hamming distances. The resulting image contains every ambient shortest walk between its vertices.

**Theorem 1.4 (A convex induced punctured cube or K₂,₃).**

$$\forall (V : Type) [\operatorname{Finite}\left(V\right)] (G : \operatorname{SimpleGraph}\left(V\right)), \operatorname{Connected}\left(G\right) \land (\exists \mu \in V, \operatorname{Medico}\left(G, \mu\right)) \land (\exists r \in V, \neg \operatorname{Medico}\left(G, r\right)) \land \neg \operatorname{Induced}\left(G, K_{{2,4}}\right) \implies (\operatorname{ConvexInduced}\left(G, \left(Q_{3}\right)^{-}\right) \lor \operatorname{ConvexInduced}\left(G, K_{{2,3}}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_convex_punctured_cube_or_k23` (`✓ std3`). ∎

*Resolves.* `Problems/yan-xie-huang-xu-2026-problem-5-2` (proved) by `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_convex_punctured_cube_or_k23`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"yan-xie-huang-xu-2026-problem-5-2","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_convex_punctured_cube_or_k23","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Meilin Yan, Yan-Ting Xie, Zhaoman Huang, and Shou-Jun Xu (2026). *Modularity and hypercube characterizations for k-median graphs*. DOI: [10.48550/arXiv.2612.06800](https://doi.org/10.48550/arXiv.2612.06800). URL: <https://arxiv.org/abs/2612.06800v1>.

*Commentary.*

Here Induced(G,H) means that H admits an induced embedding into G. ConvexInduced(G,H) additionally requires the image of that embedding to contain every ambient shortest walk between its vertices. By the paper's definitions, a medico vertex implies connectedness. In a connected graph the repeated vertex is the unique median whenever a triple has a repetition, so the two medico definitions coincide.

If there is an induced K₂,₃, its image is closed under ambient shortest-path intervals. In the other case, the medico root and K₂,₃ exclusion give an isometric Boolean cube labelling. The medico root satisfies the rooted quadrangle condition. A non-medico root fails that condition because quadrangles in the isometric labels give unique rooted medians. A connecting walk supplies an edge across the two root classes. The failed quadrangle at one root and square completions at the other locate a three-coordinate face with exactly one missing offset. Translating the offsets identifies the other seven vertices with the punctured Boolean 3-cube and preserves the ambient convex image.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_convex_punctured_cube`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_convex_punctured_cube_or_k23`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_finset_labelling_of_medico`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanResolution.puncturedCube3`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube](MedicoPartialCube.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/YanConvexK23](YanConvexK23.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle](YanRootedQuadrangle.md)
