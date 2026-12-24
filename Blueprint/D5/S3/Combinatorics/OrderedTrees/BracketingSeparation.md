# Bracketings over an operation with an identity

## Abstract

Different bracketings of the same factors define different functions as soon as an operation with an identity has one nonassociating triple.

A bracketing of m factors is a binary tree with m leaves, and the factors are read from left to right. The set G carries a binary operation and an element 1 with 1a = a = a1 for all a. Nothing else is assumed.

The results of this page are known. The count is stated by Kátai-Urbán and Waldhauser as Proposition 5.2 of the journal text, J. Mult.-Valued Logic Soft Comput. 39 (2022), no. 1, 111–134, Zbl 1568.06006. It is Proposition 2.2 of arXiv:2001.04656v1. The uniform positions and the two values in the first theorem are read off from its proof.

The identity must be two-sided. Subtraction of integers has only the right identity 0 and is not associative. The five bracketings of a, b, c, d give only four functions, because (a - (b - c)) - d and a - (b - (c - d)) both equal a - b + c - d. This example is a hand computation and is not compiled in Lean. For m = 0 there is no bracketing, so the count needs m ≥ 1.

**Definition 1.1 (The product along a tree).**

Lean statement: `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.productFrom`

*Formalization.* `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.productFrom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entries x(n), x(n+1), ... are multiplied in the order prescribed by the tree. A leaf reads one entry. At an inner node the right subtree starts after the entries read by the left subtree.

**Definition 1.2 (The product of a finite sequence).**

Lean statement: `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.bracketedProduct`

*Formalization.* `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.bracketedProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a tree T with m leaves and x in G^m this is the product of x(0), ..., x(m-1) bracketed by T. Every leaf reads an entry of x. For a tree with more than m leaves the missing entries are taken to be 1, and for a tree with fewer leaves the remaining entries are ignored.

**Definition 1.3 (An input with three marked entries).**

Lean statement: `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.tripleInput`

*Formalization.* `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.tripleInput` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The input has the entries u, v, w at the positions i, j, k and the entry 1 at every other position.

**Theorem 1.4 (Three positions separate two bracketings).**

$$\forall m \in \mathbb{N},\; \forall S \in \operatorname{Tree},\; \forall T \in \operatorname{Tree},\; (((\operatorname{leaves}\left(S\right) = m) \land (\operatorname{leaves}\left(T\right) = m)) \land (S \ne T)) \Rightarrow (\exists i \in \operatorname{Fin}\left(m\right),\; \exists j \in \operatorname{Fin}\left(m\right),\; \exists k \in \operatorname{Fin}\left(m\right),\; ((i < j) \land (j < k)) \land ((\forall G \in \operatorname{UnitalMagma},\; \forall u \in G,\; \forall v \in G,\; \forall w \in G,\; (\operatorname{product}\left(S, \operatorname{input}\left(i, j, k, u, v, w\right)\right) = (u \cdot v) \cdot w) \land (\operatorname{product}\left(T, \operatorname{input}\left(i, j, k, u, v, w\right)\right) = u \cdot (v \cdot w))) \lor (\forall G \in \operatorname{UnitalMagma},\; \forall u \in G,\; \forall v \in G,\; \forall w \in G,\; (\operatorname{product}\left(S, \operatorname{input}\left(i, j, k, u, v, w\right)\right) = u \cdot (v \cdot w)) \land (\operatorname{product}\left(T, \operatorname{input}\left(i, j, k, u, v, w\right)\right) = (u \cdot v) \cdot w))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.exists_positions_separating` (`✓ std3`). ∎

*Citation.* Kamilla Kátai-Urbán, Tamás Waldhauser (2022). *Multiplication of matrices over lattices*. URL: <https://arxiv.org/abs/2001.04656v1>.

*Commentary.*

Here S and T are binary trees, Fin(m) is the set of positions 0, ..., m-1, and G runs over the sets with a binary operation and a two-sided identity. The input x has the entries u, v, w at the positions i, j, k and 1 elsewhere. The positions, and which of the two trees gives (uv)w, depend on S and T alone. If (uv)w and u(vw) differ, the two bracketings give different values at x.

Entries equal to 1 disappear from a product. A subtree that reads one marked entry gives this entry, and a subtree that reads two marked entries gives their product in order. The proof is an induction on S.

Suppose first that the roots of S and T cut the factors at different places. Mark the first factor, the first factor after the earlier cut and the first factor after the later cut. In the tree with the earlier cut the left part reads u and the right part reads v and w, so its value is u(vw). In the other tree the left part reads u and v, so its value is (uv)w.

Suppose now that the roots cut at the same place. Then the left parts differ or the right parts differ. The induction hypothesis marks three positions in a part where the trees differ, and the other part has the value 1 in both trees.

**Theorem 1.5 (One function or a Catalan number of functions).**

$$\forall G \in \operatorname{UnitalMagma},\; \forall m \in \mathbb{N},\; (1 \le m) \Rightarrow (((\forall u \in G,\; \forall v \in G,\; \forall w \in G,\; (u \cdot v) \cdot w = u \cdot (v \cdot w)) \Rightarrow (\operatorname{card}\left(\{ \operatorname{product}\left(T\right) \mid \operatorname{leaves}\left(T\right) = m \}\right) = 1)) \land ((\exists u \in G,\; \exists v \in G,\; \exists w \in G,\; (u \cdot v) \cdot w \ne u \cdot (v \cdot w)) \Rightarrow (\operatorname{card}\left(\{ \operatorname{product}\left(T\right) \mid \operatorname{leaves}\left(T\right) = m \}\right) = \operatorname{C}\left(m-1\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.ncard_bracketedProduct` (`✓ std3`). ∎

*Citation.* Kamilla Kátai-Urbán, Tamás Waldhauser (2022). *Multiplication of matrices over lattices*. URL: <https://arxiv.org/abs/2001.04656v1>.

*Commentary.*

The set in the formula consists of the functions from G^m to G that send x to its product along a tree with m leaves. The number C(n) is the nth Catalan number, with C(0) = 1.

If the operation is associative, the product along every tree equals the product taken from the right, so there is one function. If some triple does not associate, two different trees with m leaves take different values at the input of the previous theorem. The functions therefore correspond to the trees with m - 1 inner nodes, and their number is C(m-1).

## References

- Truth anchor: `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.bracketedProduct`
- Truth anchor: `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.exists_positions_separating`
- Truth anchor: `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.ncard_bracketedProduct`
- Truth anchor: `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.productFrom`
- Truth anchor: `D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.tripleInput`
