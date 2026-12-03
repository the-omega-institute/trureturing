# Ternary Cartesian-tree square avoidance

## Abstract

A width-six ternary code avoiding Cartesian-tree squares of half-length at least three.

The letters are 0, 1 and 2 in increasing order, and Word is the type of sequences of these letters indexed by the natural numbers. The tree CT(x,i,h) of the half-open interval [i,i+h) is empty when h is zero. Otherwise its root is the leftmost occurrence of the minimum letter. Its left and right subtrees come from the positions before and after that root, in that order.

**Theorem 1.1 (The three distinct codewords).**

$$\forall a \in Fin\left(3\right),\; \forall b \in Fin\left(3\right),\; code\left(a\right) = code\left(b\right) \Rightarrow a = b$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Cartesian/TernarySquareFreeCode.code_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each source letter, code is a function from the six offsets 0 through 5 to the ternary alphabet. In source order 0, 1, 2, the codewords are 000101, 000221 and 022211. The pairs of letters at offsets one and three are (0,1), (0,2) and (2,2), so the code is injective.

**Theorem 1.2 (Every square-free ternary source).**

$$\forall s \in Word,\; Squarefree\left(s\right) \Rightarrow \left(\forall i \in \mathbb{N},\; \forall h \in \mathbb{N},\; 3 \le h \Rightarrow CT\left(encode\left(s\right), i, h\right) \ne CT\left(encode\left(s\right), i + h, h\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Cartesian/TernarySquareFreeCode.universal_width_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The encoded letter at index i is the letter at offset i mod 6 of the codeword for source index floor(i/6). A source is square-free when each pair of adjacent nonempty factors of equal length differs at some offset.

The fingerprint of a window of length n has one bit for each pair of offsets 0 ≤ u < v < n, ordered by v and then by u. The bit is true exactly when the letter at v is strictly smaller than every letter at offsets u through v−1. Then v is the leftmost minimum of the closed subinterval from u to v. To read the bit from the tree, recurse if the interval lies entirely on one side of the root. If it contains the root, the bit is true exactly when v is the root. Equal half-trees therefore give equal fingerprints on all corresponding subwindows that fit inside the halves.

For half-length h equal to 3 or 4, write the start phase as p and take three consecutive source letters a, b, c starting at source index floor(i/6). The halves lie in the concatenation of their codewords because p + 2h ≤ 13. The check short_exclusion compares the length-h fingerprints at offsets p and p + h for every phase and all triples with a ≠ b, with c arbitrary. It finds no equal pair among the 108 comparisons at each half-length. The sets of possible fingerprints on the two sides are disjoint for each phase and half-length except when h = 4 and p = 4. In that case, each shared fingerprint forces a = b. Square-freeness at half-length one supplies a ≠ b.

For h ≥ 5, compare the first five letters of the halves. The check phase_of_signature uses all nine ordered pairs of source letters at each of the six phases. Equal five-letter fingerprints force equal phases even if either source pair has repeated letters. Thus h = 6k for some k ≥ 1. At a fixed phase, letter_of_signature uses the same pair domain and shows that equal six-letter fingerprints force equal first source letters at phases 0 through 4 and equal second source letters at phase 5. The six-letter windows at offsets 6j for 0 ≤ j < k lie entirely within the halves. Their agreements give a source square of half-length k starting at floor(i/6), or at floor(i/6) + 1 in phase 5.

**Theorem 1.3 (An infinite ternary word).**

$$\exists x \in Word,\; \forall i \in \mathbb{N},\; \forall h \in \mathbb{N},\; 3 \le h \Rightarrow CT\left(x, i, h\right) \ne CT\left(x, i + h, h\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Cartesian/TernarySquareFreeCode.shibata_ternary_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hiroki Shibata, Takuya Mieno, Dominik Köppl, and Shunsuke Inenaga (2026). *Relaxation of Square-Freeness*. DOI: [10.48550/arXiv.2607.00674](https://doi.org/10.48550/arXiv.2607.00674). URL: <https://arxiv.org/abs/2607.00674v2>.

*Commentary.*

Let t be the zero-indexed Thue–Morse word with bits viewed as integers. The source letter at n is one plus t(n+1) minus t(n). A square of length twice h in this source would force the difference t(i+h+j) minus t(i+j) to be constant for j from zero through h. Twice that integer constant is t(i+2h) minus t(i), so it vanishes. This gives an overlap in Thue–Morse. An odd overlap period forces alternation and contradicts repetition at the period shift. An even overlap period descends to half that period on one parity class. The encoding supplies an infinite word for the Cartesian-tree equivalence cell at alphabet size three and half-length threshold three in Tables 1 and 2 of Relaxation of Square-Freeness.

## References

- Truth anchor: `D5/S1/Words/Cartesian/TernarySquareFreeCode.code_injective`
- Truth anchor: `D5/S1/Words/Cartesian/TernarySquareFreeCode.shibata_ternary_witness`
- Truth anchor: `D5/S1/Words/Cartesian/TernarySquareFreeCode.universal_width_six`
- Dependency: [D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd](../Complexity/ThueMorseReducedAbelianOdd.md)
