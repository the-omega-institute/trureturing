# A forbidden Nyldon prefix outside Proposition 9

## Abstract

The binary prefix 1000100101 is forbidden but outside the family in CPS Proposition 9.

Open Problem 11 (p. 6) asks for the forbidden-prefix language. Its second sentence asks whether any forbidden prefix lies outside the family F of Proposition 9 (p. 5). The alphabet here is the ordered two-element alphabet 0 < 1.

OmegaMath.Combinatorics.BinaryWords defines Word as a list of letters from Fin 2. Its lexLess compares the first differing letters and orders a proper prefix before its extension.

The function nf scans the word from right to left. At each letter push merges the inserted word with the first suffix factor while it is lexicographically greater. The empty word has no factors. See Algorithm 1 and Proposition 18 (p. 10).

**Definition 1.1 (Recursive Nyldon membership).**

Lean statement: `D5/S1/Words/Forbidden/NyldonPrefix.Nyldon`

*Formalization.* `D5/S1/Words/Forbidden/NyldonPrefix.Nyldon` (`✓ std3`).

*Citation.* Émilie Charlier and Manon Philibert and Manon Stipulanti (2019). *Nyldon words*. DOI: [10.48550/arXiv.1804.09735](https://doi.org/10.48550/arXiv.1804.09735). URL: <https://arxiv.org/pdf/1804.09735v2>.

*Commentary.*

A word is nonempty and has no nondecreasing factorization wholly into shorter Nyldon words. Recursion decreases word length, so letters satisfy the definition and the empty word is excluded (Definition 4, p. 4).

**Definition 1.2 (Nyldon factorization).**

Lean statement: `D5/S1/Words/Forbidden/NyldonPrefix.Factorization`

*Formalization.* `D5/S1/Words/Forbidden/NyldonPrefix.Factorization` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The factors concatenate to the word, are pairwise nondecreasing in lexicographic order, and each belongs to Nyldon.

**Definition 1.3 (Forbidden prefixes).**

Lean statement: `D5/S1/Words/Forbidden/NyldonPrefix.ForbiddenPrefix`

*Formalization.* `D5/S1/Words/Forbidden/NyldonPrefix.ForbiddenPrefix` (`✓ std3`).

*Citation.* Émilie Charlier and Manon Philibert and Manon Stipulanti (2019). *Nyldon words*. DOI: [10.48550/arXiv.1804.09735](https://doi.org/10.48550/arXiv.1804.09735). URL: <https://arxiv.org/pdf/1804.09735v2>.

*Commentary.*

For every finite binary extension u, the concatenation p u fails Nyldon membership (Definition 8, p. 5).

**Definition 1.4 (The family F of Proposition 9).**

Lean statement: `D5/S1/Words/Forbidden/NyldonPrefix.FamilyF`

*Formalization.* `D5/S1/Words/Forbidden/NyldonPrefix.FamilyF` (`✓ std3`).

*Citation.* Émilie Charlier and Manon Philibert and Manon Stipulanti (2019). *Nyldon words*. DOI: [10.48550/arXiv.1804.09735](https://doi.org/10.48550/arXiv.1804.09735). URL: <https://arxiv.org/pdf/1804.09735v2>.

*Commentary.*

There is a decomposition p = p1 p2 p3 with p1 Nyldon and p1 at most p2 in lexicographic order. For every u and every Nyldon factorization n :: ns of p2 p3 u, the length of n is at least the length of p2.

**Theorem 1.5 (The explicit witness).**

$$\exists p \in \operatorname{Word},\; p = [1,0,0,0,1,0,0,1,0,1] \land \operatorname{ForbiddenPrefix}\left(p\right) \land \neg \operatorname{FamilyF}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Forbidden/NyldonPrefix.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Émilie Charlier and Manon Philibert and Manon Stipulanti (2019). *Nyldon words*. DOI: [10.48550/arXiv.1804.09735](https://doi.org/10.48550/arXiv.1804.09735). URL: <https://arxiv.org/pdf/1804.09735v2>.

*Commentary.*

The word 1000100101 is a forbidden prefix and does not belong to F. The algorithm bridge proves that every computed factor is nonempty and recomputes to a singleton. A lexicographic upper bound on its output propagates backwards through every merge. This gives a concatenation law for ordered singleton factors. Word-length induction then establishes equivalence with recursive Nyldon membership, followed by existence and uniqueness of the nondecreasing factorization. For an arbitrary finite extension, the computed first factor is either 1000 or 1000100, of lengths four and seven. Both are shorter than the ten-letter prefix, which excludes Nyldon membership by the bridge. Every element of F has a fixed first Nyldon factor over all extensions, because p2 is a prefix of the first suffix factor and p1 can be prepended in nondecreasing order. The empty extension gives (1000100,101), whereas extension by 0 gives (1000,1001010). The first factors differ, excluding membership in F. The result answers the existence question in the second sentence of Open Problem 11. The characterization of the entire forbidden-prefix language remains open here. The Lean declaration is unfrozen.

## References

- Truth anchor: `D5/S1/Words/Forbidden/NyldonPrefix.Factorization`
- Truth anchor: `D5/S1/Words/Forbidden/NyldonPrefix.FamilyF`
- Truth anchor: `D5/S1/Words/Forbidden/NyldonPrefix.ForbiddenPrefix`
- Truth anchor: `D5/S1/Words/Forbidden/NyldonPrefix.Nyldon`
- Truth anchor: `D5/S1/Words/Forbidden/NyldonPrefix.result`
