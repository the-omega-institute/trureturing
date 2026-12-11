# Rooted quadrangles and punctured cube faces

## Abstract

Rooted quadrangles characterize rooted medians in isometrically labelled graphs and locate convex punctured cube faces.

**Definition 1.1 (Toggle a label coordinate).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.toggle`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.toggle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On finite subsets of a coordinate type with decidable equality, toggling one coordinate takes the symmetric difference of the subset with that coordinate's singleton.

**Definition 1.2 (The quadrangle condition in labels).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.LabelQuadrangle`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.LabelQuadrangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix a set of finite labels and a root label. For any label in the set, choose two distinct coordinates in which the label differs from the root. If each single toggle stays in the set, the double toggle must also stay in the set.

**Definition 1.3 (The quadrangle condition at a vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.RootedQuadrangle`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.RootedQuadrangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix a root of a simple graph. If a vertex has two distinct neighbors one step closer to the root, they must share a neighbor two steps closer to the root than the original vertex.

**Theorem 1.4 (Quadrangles in graph and label coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.rootedQuadrangle_iff_labelQuadrangle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.rootedQuadrangle_iff_labelQuadrangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meilin Yan, Yan-Ting Xie, Zhaoman Huang, and Shou-Jun Xu (2026). *Modularity and hypercube characterizations for k-median graphs*. DOI: [10.48550/arXiv.2612.06800](https://doi.org/10.48550/arXiv.2612.06800). URL: <https://arxiv.org/abs/2612.06800v1>.

*Commentary.*

Let L be an injective labelling by finite sets of coordinates with decidable equality. Assume $\operatorname{d}\left(x, y\right) = \lvert \operatorname{L}\left(x\right) \Delta \operatorname{L}\left(y\right) \rvert$ for every pair of vertices, where Δ denotes symmetric difference. A descending edge changes a single coordinate toward the root label. The graph quadrangle condition at a root holds exactly when the label quadrangle condition holds in the image of L at that root's label.

**Theorem 1.5 (Medico roots satisfy the quadrangle condition).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.rootedQuadrangle_of_medico`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.rootedQuadrangle_of_medico` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meilin Yan, Yan-Ting Xie, Zhaoman Huang, and Shou-Jun Xu (2026). *Modularity and hypercube characterizations for k-median graphs*. DOI: [10.48550/arXiv.2612.06800](https://doi.org/10.48550/arXiv.2612.06800). URL: <https://arxiv.org/abs/2612.06800v1>.

*Commentary.*

At a medico root, the median of the root and two distinct lower neighbors completes their downward square.

**Theorem 1.6 (An edge where the quadrangle condition changes).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.exists_adj_good_bad_of_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.exists_adj_good_bad_of_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a connected graph has a root satisfying the quadrangle condition and a root failing it, some adjacent pair has the same two properties. Take the first failing vertex on a walk from one root to the other.

**Theorem 1.7 (Unique medians at a quadrangle root).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.existsUnique_median_of_rootedQuadrangle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.existsUnique_median_of_rootedQuadrangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meilin Yan, Yan-Ting Xie, Zhaoman Huang, and Shou-Jun Xu (2026). *Modularity and hypercube characterizations for k-median graphs*. DOI: [10.48550/arXiv.2612.06800](https://doi.org/10.48550/arXiv.2612.06800). URL: <https://arxiv.org/abs/2612.06800v1>.

*Commentary.*

In a graph with the same injective, distance-preserving labels, a root satisfying the quadrangle condition has a unique median with every pair of vertices, including repetitions. The root supplies a vertex, and distinct labels give positive distance and hence reachability, so the graph is connected. Rank descent gives existence. After translating the root label to the empty set, the three median distance equalities force the median label to be the intersection of the translated labels of the pair.

**Theorem 1.8 (A convex cube face with one missing vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.exists_convex_punctured_cube_face`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.exists_convex_punctured_cube_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meilin Yan, Yan-Ting Xie, Zhaoman Huang, and Shou-Jun Xu (2026). *Modularity and hypercube characterizations for k-median graphs*. DOI: [10.48550/arXiv.2612.06800](https://doi.org/10.48550/arXiv.2612.06800). URL: <https://arxiv.org/abs/2612.06800v1>.

*Commentary.*

Suppose two adjacent roots have opposite quadrangle status in a graph with the same isometric labels. There are a base label, a set of three varying coordinates, and a missing subset of them. A subset of those coordinates occurs as an offset from the base exactly when it differs from the missing subset. The seven remaining offsets give a vertex injection that preserves symmetric-difference distance and whose induced image contains every ambient shortest walk between its vertices. A coordinate on which the endpoints agree cannot change along such a walk.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.LabelQuadrangle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.RootedQuadrangle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.existsUnique_median_of_rootedQuadrangle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.exists_adj_good_bad_of_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.exists_convex_punctured_cube_face`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.rootedQuadrangle_iff_labelQuadrangle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.rootedQuadrangle_of_medico`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle.toggle`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph](MedicoConvexSubgraph.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube](MedicoPartialCube.md)
