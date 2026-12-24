---
bibkey: marikov2026polyominoinclusion
authors: Andrey Marikov
year: 2026
title: "The polyomino inclusion problem is undecidable"
doi: 10.48550/arXiv.2612.24925
url: https://arxiv.org/abs/2612.24925v1
claim: "Section 8(4) asks whether two copies of a snake period suffice to certify its infinite repetition."
strata_touched:
  - D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake
license: citation-only
triage: anchor
---

# The two-copy test for periodic snake words

Section 2.1 identifies cells with integer coordinate pairs. Two cells share
a side exactly when their Manhattan distance is one. A snake walk has
distinct vertices, side adjacency at consecutive indices and no side
adjacency at nonconsecutive indices. Diagonal corner contacts are permitted.
The words use the four unit moves east, north, west and south.
[§2.1, p. 2](https://arxiv.org/pdf/2612.24925v1#page=2)

Section 8(4) asks “Prove that if QQ is a snake word then so is Qω.”
It reports exhaustive confirmation through length 20 and credits David.
The periodic word is defined for a nonempty period. Lemma 3.5 gives a
different finite test for an ultimately periodic, forbidden-family-avoiding
snake, with its number of copies depending on the prefix, the displacement,
and the forbidden word lengths. [§8(4), p. 9](https://arxiv.org/pdf/2612.24925v1#page=9) ·
[Lemma 3.5, p. 4](https://arxiv.org/pdf/2612.24925v1#page=4)

## Prior publication

- Yann David’s archived message of 31 January 1997, item 1(a), states that
  all finite powers are valid snakes iff the square is. Every pair of
  indices in the infinite trace belongs to some finite power, so this
  is the same criterion. The item states it without a proof. Item 1(b)
  is a separate proposed test for attaching a periodic tail to a prefix.
  [David’s message](https://ics.uci.edu/~eppstein/junkyard/polyomino-inclusion.html)
- Marikov’s Zenodo report lists the assertion as Conjecture 4.1′, says
  that David gave no proof and that the author has none, and reports a
  check through length 16. The two length bounds refer to their respective
  documents. [Zenodo report](https://doi.org/10.5281/zenodo.24707141)
- Chen, Doty, Maňuch, Rafiey and Stacho prove that a simple planar curve
  from p to p + kv intersects its translate by v for positive integral k
  and nonzero v. Loop erasure gives a simple path for the square-lattice
  use, and intersecting unit lattice segments share a vertex.
  Lemma 3.4 gives the corresponding separation of translates of a
  simple curve. This is the prior geometric ingredient.
  [Chen et al., Lemma 3.4 and Corollary 3.5](https://arxiv.org/pdf/1411.6672v1#page=6)
- Demaine et al. prove a related nonoverlap theorem for translates of a
  bounded, connected regular closed planar shape. Its regular-closed
  hypothesis and interior-overlap convention matter when comparing it
  with vertex and side contacts of lattice paths.
  [Demaine et al., Lemma 6.3](https://arxiv.org/abs/1212.4756v1)
- Clisby’s endless self-avoiding walk test checks vertex collisions
  modulo the period displacement. Nonconsecutive side contacts are
  allowed by that self-avoidance definition.
  [Clisby, §§1–3](https://arxiv.org/abs/1302.2796v1)

The statement and planar translation ingredient were public before
preregistration. The cited works and bounded search did not identify an
earlier proof of the full side-contact criterion. Proof priority beyond
that search is unverified.

## Source rights

The pinned arXiv record gives CC BY 4.0, as does the Zenodo record.
This note uses citations, a short attributed statement and paraphrases.
The Lean source implements the lattice proof independently of any
typeset source text. Chen et al.’s arXiv record gives arXiv a nonexclusive
distribution license. The David archive is cited as a dated statement.
[Marikov v1 record](https://arxiv.org/abs/2612.24925v1) ·
[Zenodo record](https://zenodo.org/records/24707141) ·
[Chen et al. v1 record](https://arxiv.org/abs/1411.6672v1)

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2612.24925
- URL: https://arxiv.org/abs/2612.24925v1
- PDF: https://arxiv.org/pdf/2612.24925v1
- Section 2.1 gives the snake word and side-adjacency definitions on printed page 2.
- Lemma 3.5 gives the length- and displacement-dependent test on printed page 4.
- Section 8(4) states the two-copy question on printed page 9.
