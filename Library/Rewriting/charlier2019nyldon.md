---
bibkey: charlier2019nyldon
authors: Émilie Charlier and Manon Philibert and Manon Stipulanti
year: 2019
title: Nyldon words
doi: 10.48550/arXiv.1804.09735
url: https://arxiv.org/pdf/1804.09735v2
claim: Proposition 9 gives a family of forbidden Nyldon prefixes. Open Problem 11 asks for the entire language and, specifically, whether the family is exhaustive.
strata_touched:
  - D5/S1/Words/Forbidden/NyldonPrefix
license: citation-only
triage: anchor
---

# Nyldon words

## Verified locator

arXiv v2 (DOI `10.48550/arXiv.1804.09735`).
https://arxiv.org/pdf/1804.09735v2

Definition 4 defines Nyldon words recursively over a totally ordered alphabet.
Letters are Nyldon. A longer word is Nyldon exactly when it has no
lexicographically nondecreasing factorization into shorter Nyldon words.
[arXiv v2, p. 4, Definition 4](https://arxiv.org/pdf/1804.09735v2#page=4)

Definition 8 calls a finite word forbidden if no Nyldon word starts with it.
Proposition 9 proves that every word in $F$ is forbidden. The family $F$
consists of words with a decomposition $p_1p_2p_3$ in which $p_1$ is Nyldon,
$p_1\leq_{\mathrm{lex}}p_2$, and the first factor in every Nyldon
factorization of $p_2p_3u$ has length at least $|p_2|$ for every finite word
$u$, including the empty word.
[arXiv v2, p. 5, Definition 8 and Proposition 9](https://arxiv.org/pdf/1804.09735v2#page=5)

Open Problem 11 asks for a characterization of the whole forbidden-prefix
language and specifically asks whether there are forbidden prefixes outside
the family in Proposition 9. [arXiv v2, p. 6, Open Problem 11](https://arxiv.org/pdf/1804.09735v2#page=6)

Algorithm 1 prepends letters from right to left and merges adjacent factors
while the first is lexicographically greater than the second. Proposition 18
proves that the algorithm halts and outputs the Nyldon factorization for
every nonempty finite input.
[arXiv v2, p. 10, Algorithm 1 and Proposition 18](https://arxiv.org/pdf/1804.09735v2#page=10)
