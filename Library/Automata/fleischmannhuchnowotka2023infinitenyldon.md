---
bibkey: fleischmannhuchnowotka2023infinitenyldon
authors: Pamela Fleischmann; Annika Huch; Dirk Nowotka
year: 2023
title: "Infinite Nyldon words"
doi: null
url: https://theorietag2023.mpi-sws.org/theorietag2023-proceedings.pdf
claim: "Theorem 3.1 gives a unique Nyldon factorization of each right-infinite word, with either an infinite final factor or an infinite sequence of finite factors."
strata_touched:
  - D5/S1/Words/Nyldon/InfiniteUniqueness
license: citation-only
triage: anchor
---

# Infinite Nyldon words

In Anthony W. Lin and Georg Zetzsche (eds.), *Theorietag 2023*,
RPTU & MPI-SWS Kaiserslautern technical report, pp. 25–28.

## Verified locator

https://theorietag2023.mpi-sws.org/theorietag2023-proceedings.pdf

Section 2 (p. 26) defines right-infinite words, lexicographic order
and the finite Nyldon predicate. Theorem 3.1 (p. 27) gives a unique
nondecreasing Nyldon factorization of each right-infinite word. Its
first form has finitely many factors ending in an infinite Nyldon word.
Its second form (class II) is an infinite sequence of finite, nonempty
Nyldon words whose concatenation gives the whole word.

`InfiniteUniqueness.typeOne_unique` covers at-most-one for the second form
over finite totally ordered alphabets. At an arbitrary offset in Lean,
the word being factored is the suffix starting at that offset.
Kishi et al.'s Theorem 3 supplies the explicit class II sequence for the
Thue–Morse word. [Kishi et al. literature note](kishikainakashimainenagabannai2025nyldon.md)
