# Rossi's EL-labeling conjecture

## Abstract

Inversion labels extend to two EL-labelings of the permutohedron face lattice.

**Theorem 1.1 (Maximal chains and saturated chains).**

$$\forall n \in \mathbb{N},\; \forall x \in \operatorname{Face}\left(n\right),\; \forall y \in \operatorname{Face}\left(n\right),\; x \le y \Rightarrow (\forall s \in \operatorname{Set}\left(\operatorname{Face}\left(n\right)\right),\; \operatorname{MaximalChain}\left(x, y, s\right) \Leftrightarrow (\exists c \in \operatorname{Chains}\left(x, y\right),\; (\operatorname{Vertices}\left(c\right) = s) \land (\forall d \in \operatorname{Chains}\left(x, y\right),\; \operatorname{Vertices}\left(d\right) = s \Rightarrow (d = c))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals.intervalMaxChain_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

For any natural n, comparable faces x and y, and set S of faces, S is maximal by inclusion among chains in the closed interval from x to y exactly when there exists a unique saturated chain from x to y with vertex set S.

The face type is finite since a nonempty face is determined by a finite set of cuts, with one extra element for the bottom face. Maximality forces both endpoints. Unless they coincide, the least vertex above the lower endpoint is a cover, since an intermediate face could otherwise be inserted. Induct on the finite vertex set after removing the lower endpoint. Conversely a saturated path allows no insertion between consecutive vertices, and the vertex set determines the next cover at each step.

**Theorem 1.2 (Strict and weak EL-labelings with prescribed bottom edges).**

$$\forall n \in \mathbb{N},\; 2 \le n \Rightarrow (\exists s \in \operatorname{Labels}\left(n\right),\; \exists w \in \operatorname{Labels}\left(n\right),\; (\forall p \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \forall h \in \operatorname{BottomCover}\left(p\right),\; (\operatorname{Val}\left(s, \operatorname{Edge}\left(p, h\right)\right) = \operatorname{Inv}\left(p\right)) \land (\operatorname{Val}\left(w, \operatorname{Edge}\left(p, h\right)\right) = \operatorname{Inv}\left(p\right))) \land (\forall x \in \operatorname{Face}\left(n\right),\; \forall y \in \operatorname{Face}\left(n\right),\; x \le y \Rightarrow (\exists c \in \operatorname{Chains}\left(x, y\right),\; (\forall d \in \operatorname{Chains}\left(x, y\right),\; \operatorname{Strict}\left(s, d\right) \Leftrightarrow d = c) \land ((\forall d \in \operatorname{Chains}\left(x, y\right),\; \operatorname{Weak}\left(w, d\right) \Leftrightarrow d = c) \land (\forall d \in \operatorname{Chains}\left(x, y\right),\; d \ne c \Rightarrow ((\operatorname{Lex}\left(s, c, d\right)) \land (\operatorname{Lex}\left(w, c, d\right))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals.rossi_conjecture_8_7` (`✓ std3`). ∎

*Resolves.* `Problems/rossi-2026-el-labeling` (proved) by `D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals.rossi_conjecture_8_7`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rossi-2026-el-labeling","declaration_gid":"D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals.rossi_conjecture_8_7","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

Rossi's Conjecture 8.7 in arXiv:2611.25741v1 asks for a cover labeling with integer values from zero through n choose two, assigning the inversion count of each permutation to its bottom edge. Section 8.1 requires a unique rising maximal chain in each interval that is strictly lexicographically first. The construction here proves both readings of increasing and gives the same selected chain for both.

Labels(n) is the function type from covers of Face(n) to Fin(n choose two plus one). A permutation p lists the entries in increasing position order. Inv(p) counts pairs of positions in ascending order whose values are in descending order. BottomCover(p) is the cover proposition from bottom to the atom of p. Edge(p,h) packages that cover using h. Label values in the displayed equalities are read as natural numbers.

Chains(x,y) is the type of saturated cover paths from x to y. Strict(s,d) and Weak(w,d) mean that the word along d has strictly increasing and weakly increasing adjacent labels respectively. Lex(s,c,d) compares the words along c and d under s in strict lexicographic order on natural labels. Lex(w,c,d) uses w with the same strict order.

For an interval starting above bottom, choose the least available merge label at each step. For an interval from bottom to a nonempty face, first choose its blockwise increasing atom. It has the unique least bottom label and all feasible first merges strictly increase that label. Every other atom with a suffix in the interval has an available descent. A rising suffix would start with a bad merge, causing a strict drop from its bottom label.

On merge edges the weak labeling subtracts the source rank. Merge labels are at least that rank and source ranks rise by one. The first merge from an atom has rank zero, so the comparison to its bottom edge preserves rising-chain membership. An interval with equal endpoints has the empty label word.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals.intervalMaxChain_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals.rossi_conjecture_8_7`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals](RossiBottomIntervals.md)
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals](RossiGreedyIntervals.md)
