# An occurrence-preserving involution for D004

## Abstract

A size-preserving involution transports the D004 mesh occurrence counts on 132-avoiding permutations.

**Theorem 1.1 (The involution transports the two occurrence counts).**

$$\forall n \in \mathbb{N},\; \forall p \in \operatorname{Av132}\left(n\right),\; (\operatorname{permutationMap}\left(n, \operatorname{permutationMap}\left(n, p\right)\right) = p \land \operatorname{a17}\left(\operatorname{val}\left(\operatorname{permutationMap}\left(n, p\right)\right)\right) = \operatorname{a3}\left(\operatorname{val}\left(p\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/MeshD004.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Akyedeli Galehenbek, Alice L. L. Gao, Sergey Kitaev, Ya-Xing Li, Yun Li, Amirzhan Zhanseitov (2026). *Distributions of mesh patterns of short lengths on 132-avoiding permutations*. DOI: [10.48550/arXiv.2612.02532](https://doi.org/10.48550/arXiv.2612.02532). URL: <https://arxiv.org/abs/2612.02532v2>.

*Commentary.*

The set Av132(n) consists of permutations of 1 through n avoiding 132. Its empty word has size zero. The patterns a3 and a17 have order 12. Their shaded lower-left corners are {(0,0),(0,1)} and {(0,0),(1,1)}, with position before value.

Split a nonempty permutation at its maximum. The left block lies above the right block in value, since a left entry below a right entry would form a 132 with the maximum. Apply the same split recursively to obtain an ordered binary tree. Conversely, label each root by the largest available rank and use the lower ranks on its right subtree.

The map reflects the entire left subtree at each node on the right spine. It preserves the number of nodes, and applying it twice restores all subtrees.

Write A and B for the two counts. For a root pair of a3, the first selected entry must start the left block, since every preceding entry there lies below the root. For a root pair of a17 the first entry must be a left-to-right minimum and a right-to-left maximum in the left block. The count S of these entries receives the right subtree's contribution and one new entry exactly when the left subtree is empty. Internal pairs retain their counts and no increasing pair crosses the two blocks.

Under full reflection, the sum B+S on a tree equals A on the original tree plus one for a nonempty tree. In the recursive step the nonempty indicator of the original right subtree and its empty indicator sum to one. At a node of the involution, the reflected left subtree contributes this sum B+S, and the recursively transformed right subtree contributes its original A count. This yields the stated equality.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/MeshD004.result`
