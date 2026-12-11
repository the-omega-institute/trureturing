---
bibkey: aoki2005markov
authors: Satoshi Aoki, Akimichi Takemura
year: 2005
title: Markov chain Monte Carlo exact tests for incomplete two-way contingency tables
doi: 10.1080/00949650410001690079
url: https://www.i.u-tokyo.ac.jp/edu/course/mi/report/2002/METR02-08.pdf
claim: "The df1 loops form the unique minimal Markov basis for arbitrary structural zeros; a chord splits a non-df1 loop into smaller loops."
strata_touched:
  - D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement
  - D5/S3/Combinatorics/Graph/BinaryFiberSwitches/Classification
license: citation-only
triage: anchor
---
<!-- GID: D5/L/Combinatorics/aoki2005markov -->
# Incomplete two-way contingency tables

## Verified locator

Journal DOI: https://doi.org/10.1080/00949650410001690079

Opened precursor: https://www.i.u-tokyo.ac.jp/edu/course/mi/report/2002/METR02-08.pdf

The journal version is cited as Aoki and Takemura (2005) by Hara and
Takemura. The explicit proof locators below refer to the METR02-08
precursor, not to an assumed matching pagination of the journal article.

Lemma 2, pages 7--8, characterizes df1 loops: the selected row-column
subtable has exactly two allowed cells in each row and column. Its proof,
equation (5), splits a loop at an additional allowed cell into two smaller
loops intersecting only at that chord, with opposite signs there. Page 8,
equation (6) and the following paragraph, identify the two-element fiber
consisting of the positive and negative matching parts of a df1 loop.
Theorem 1, pages 8--9, states that df1 loops of degrees two through
min(I,J) form the unique minimal Markov basis. Its proof orders the two
submoves so that no negative entry is introduced.

## Binary versus unrestricted boundary

The tables in Theorem 1 are unrestricted nonnegative integer tables with
fixed labeled row and column totals and arbitrary structural zeros.
Avoiding negative entries does not prevent an intermediate entry from
exceeding one. This theorem alone is therefore insufficient for binary
switch connectivity. The binary assertion is Hara--Takemura Theorem 3.1,
recorded in [the binary-table note](hara2009connecting.md).

The native Boolean refinement uses the same chord geometry, with zero-based
cyclic indexing and red/blue matchings. It separately proves that the
initial chord bit selects one of two orders, each intermediate remains
Boolean and supported with every margin unchanged, the chord is restored,
and the composed endpoint is the original cycle flip. This is a faithful
formal adaptation of a known argument, not a claim that the unrestricted
theorem already proves the cap-one invariant or a claim of mathematical
novelty. Citation-only records attribution; no license to redistribute the
paper or external proof code is asserted, and none is copied here.
