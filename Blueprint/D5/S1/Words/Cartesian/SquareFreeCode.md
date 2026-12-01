# Binary Cartesian-tree square avoidance

## Abstract

An infinite binary word avoids Cartesian-tree squares of half-length at least four.

For alphabet size two and threshold four, Table 1 of Shibata, Mieno, Köppl and Inenaga, Relaxation of Square-Freeness (arXiv:2607.00674v2), has a question mark and Table 2 marks infinity as conjectural. The pre-probe candidate was the paper's fixed point from a under a → abc, b → ac, c → b, encoded by a → 0000, b → 0101, c → 1111. It begins 000001011111. At zero-based start 2 and half-length 4 its halves are 0001 and 0111, both with the same four-node right path. The width-five encoding below is a later construction. The dossier's bounded prior-art search found no earlier all-position result for this specific cell.

**Definition 1.1 (Ordered tree shapes).**

$$Shape : Type$$

*Formalization.* `D5/S1/Words/Cartesian/SquareFreeCode.Shape` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A shape is an ordered binary tree without node labels. Equality compares the left and right subtrees in order and is decidable.

**Definition 1.2 (The empty shape).**

$$empty : Shape$$

*Formalization.* `D5/S1/Words/Cartesian/SquareFreeCode.empty` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The empty constructor has no root.

**Definition 1.3 (A root with two ordered subtrees).**

$$fork : (Shape \to (Shape \to Shape))$$

*Formalization.* `D5/S1/Words/Cartesian/SquareFreeCode.fork` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first argument is the left subtree and the second is the right subtree.

**Definition 1.4 (The Cartesian-tree shape of a binary list).**

$$shape : (\operatorname{List}\left(Bool\right) \to Shape)$$

*Formalization.* `D5/S1/Words/Cartesian/SquareFreeCode.shape` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use false before true and choose the leftmost minimum at every root. If there is a zero, the first zero is the root. Its left subtree is a right path on the leading ones and its right subtree is computed on the suffix after that zero. An all-one list gives a right path of its length, including the empty shape at length zero.

**Definition 1.5 (The Cartesian-tree shape of a factor).**

$$window : ((\mathbb{N} \to Bool) \to (\mathbb{N} \to (\mathbb{N} \to Shape)))$$

*Formalization.* `D5/S1/Words/Cartesian/SquareFreeCode.window` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a one-sided binary word w, start i and length h, take the bits at positions i through i+h−1 in order and apply shape. The interval is half-open and can be empty.

**Theorem 1.6 (An infinite binary word for every half-length at least four).**

$$\exists w \in (\mathbb{N} \to Bool),\; \forall i \in \mathbb{N},\; \forall h \in \mathbb{N},\; 4 \le h \Rightarrow \operatorname{window}\left(w, i, h\right) \ne \operatorname{window}\left(w, i + h, h\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Cartesian/SquareFreeCode.shibata_binary_witness` (`✓ std3`). ∎

*Resolves.* `Problems/shibata-mieno-koppl-inenaga-2026-cartesian-tree-square-free` (proved) by `D5/S1/Words/Cartesian/SquareFreeCode.shibata_binary_witness`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"shibata-mieno-koppl-inenaga-2026-cartesian-tree-square-free","declaration_gid":"D5/S1/Words/Cartesian/SquareFreeCode.shibata_binary_witness","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hiroki Shibata, Takuya Mieno, Dominik Köppl, and Shunsuke Inenaga (2026). *Relaxation of Square-Freeness*. URL: <https://arxiv.org/abs/2607.00674v2>.

*Commentary.*

Encode a square-free ternary source by sending 0, 1 and 2 to 00011, 00101 and 01100 in source order. The scan used in the proof computes the same shape as the leftmost-minimum recursion. Deleting the first or last bit removes the corresponding extreme inorder node and splices in its remaining child, if present. Iterating both deletions shows that equal trees agree on every pair of corresponding inorder subintervals.

At half-lengths 4, 5 and 6 the two halves fit inside four codewords at every phase. The finite check compares their trees at all five phases of all 18 square-free length-four ternary contexts, giving 90 comparisons per half-length. For h at least 7, equality on the length-seven prefixes forces equal phases. This follows from the 12 ternary triples with unequal neighbors at each of the five phases. Equal phases imply h=5k with k positive. At a common phase the length-five tree determines the first of its two source letters at phases 0 through 3 and the second at phase 4. The check ranges over all nine ordered pairs at each phase. The k corresponding windows along each half then give equal adjacent source blocks of length k, a contradiction.

Take the source letter at n to be one plus m(n+1) minus m(n), where m(n) is the parity of the binary digit sum of n. Its even positions copy the bit at half the index and its odd positions complement the bit at the floor of half the index. An odd overlap period forces alternation and contradicts equality at the period shift. An even overlap period descends to half the period on a single parity class. A square of half-length p in the source makes m(i+p+j)−m(i+j) constant for 0≤j≤p. The endpoint bits force twice that constant into the interval from −1 to 1, so the constant vanishes and gives the excluded overlap.

## References

- Truth anchor: `D5/S1/Words/Cartesian/SquareFreeCode.Shape`
- Truth anchor: `D5/S1/Words/Cartesian/SquareFreeCode.empty`
- Truth anchor: `D5/S1/Words/Cartesian/SquareFreeCode.fork`
- Truth anchor: `D5/S1/Words/Cartesian/SquareFreeCode.shape`
- Truth anchor: `D5/S1/Words/Cartesian/SquareFreeCode.shibata_binary_witness`
- Truth anchor: `D5/S1/Words/Cartesian/SquareFreeCode.window`
- Dependency: [D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd](../Complexity/ThueMorseReducedAbelianOdd.md)
