---
bibkey: hara2009connecting
authors: Hisayuki Hara, Akimichi Takemura
year: 2009
title: Connecting tables with zero-one entries by a subset of a Markov basis
doi: 10.1090/conm/516/10176
url: https://arxiv.org/abs/0908.4461v2
claim: "Under arbitrary structural zeros, df1 loops connect every binary fixed-margin fiber."
strata_touched:
  - D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement
  - D5/S3/Combinatorics/Graph/BinaryFiberSwitches/Classification
license: citation-only
triage: anchor
---
<!-- GID: D5/L/Combinatorics/hara2009connecting -->
# Binary tables with structural zeros

## Verified locator

DOI: https://doi.org/10.48550/arXiv.0908.4461

Source version: https://arxiv.org/abs/0908.4461v2

Section 3.3, Definition 3.1, page 12, defines a df1 loop on the
allowed-cell set S by the absence of a smaller loop in its selected
row-column subtable. The following equivalent condition says that this
subtable contains exactly two allowed cells in each selected row and column.
Theorem 3.1, page 13, states that df1 loops of degrees two through
min(I,J) connect every zero-one fiber of the quasi-independence model.
The sufficient statistics are all labeled row and column sums; cells outside
S are structural zeros. The proof is omitted, with an explicit reference to
the proof of Aoki and Takemura's Theorem 1.

## Source correspondence

The allowed cells S correspond to E, and zero-one tables to the native
Boolean tables, pointwise by false mapping to zero and true mapping to one.
A degree-k loop has k distinct rows and k distinct columns. Its two signed
halves are the native red and blue matchings. The df1 condition is precisely
that their tagged bipartite cycle has no additional allowed edge among its
vertices. Degree two is a supported checkerboard rectangle.

Consequently, when all induced cycles have length four, the theorem gives
rectangle connectivity of every binary fiber. Conversely a longer induced
cycle has the two alternating matching tables with degree-one margins;
no rectangle can leave either table. The full graph-language equivalence
is this source-backed consequence, rather than a verbatim statement of
Theorem 3.1. Arbitrary finite labeled carriers, independent universes and
tagged equal row/column carriers are the formal representation used here.

## Formality and attribution boundary

This is known mathematics, with no claim of novelty or open-problem
resolution. The source's binary theorem supplies the appropriate cap-one
setting. Its omitted proof is not a compiled Lean supplier. The native
formalization proves the two possible chord-bit orders, restoration of the
chord and all off-cycle cells, and preservation of every labeled margin.
The related unrestricted proof is described in
[the Aoki--Takemura note](aoki2005markov.md); nonnegativity alone does not
establish the binary intermediate invariant. No mixing or path-length
estimate follows from the cited theorem. This note contains citation and
mathematical paraphrase only; no paper text or implementation is copied.
