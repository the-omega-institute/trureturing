---
bibkey: iyer2026universalminimalflows
authors: Sumun Iyer
year: 2026
title: Universal minimal flows of homeomorphism groups of continua
doi: null
url: https://arxiv.org/abs/2606.20407v1
claim: Definitions 6 and 7 introduce the approximate Ramsey property and degree for projective Fraisse categories, with the metrizability criterion in Corollary 28.
strata_touched: []
license: citation-only
triage: anchor
---

# Approximate Ramsey degrees of finite paths

The approximate Ramsey degree of the finite reflexive path is defined using relational epimorphisms and closed radius-one balls. It is relevant to the universal minimal flow of the homeomorphism group of the pseudo-arc through the projective Fraisse criterion. The radius-one approximate degree of the six-vertex path is two. [Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1293#issuecomment-7355677446)

## Exponential lower bound from robust first-entry orders

In the unpointed finite reflexive path category with Iyer's closed radius-one neighborhoods, for every \(n\ge1\),
\[
\operatorname{Ardeg}(P_n)\ge 2^{\lfloor(n-1)/3\rfloor}.
\]
In particular \(P_7\) has degree at least four. Partition the path into consecutive bands with centers spaced by three. Color epimorphisms by the first-discovery order of the bands, an interval-prefix permutation. There are exactly \(2^{\lfloor(n-1)/3\rfloor}\) such orders. For every arbitrary common factor, radial walks about its initial image force every order throughout a whole radius-one ball by visiting the robust centers. This gives distinct singleton palettes and proves the unrestricted lower bound. Independent review checked the exact quantifiers and finite-state certificates. Finiteness beyond the eight-vertex case remains open.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1293#issuecomment-7397151803)

## Infinite exact projective Ramsey degrees

For every finite reflexive path \(P_n\) with \(n\ge 3\), the exact
projective Ramsey degree in the unpointed finite-path category is
infinite. For a power of two \(m\), color a surjective walk by the
number of directed \(0\to1\) steps strictly before its first visit
to \(2\), modulo \(m\). Choose an intermediate path whose farther
side from any starting vertex contains more than \(2m^2+n-3\)
edges. For an arbitrary factor, take its first hit of the label
assigned to \(2\). On the preceding oriented interval, forward
crossings of each eligible edge exceed backward crossings by one.
A common residue class contains at least \(2m\) eligible edges.
Switching between \(1\) and \(0\) on any \(2j\) of them then gives
composition color \(j(2a+1)\bmod m\), where \(a\) is their common
backward residue. These colors exhaust the palette.

The first-discovery statistic extends Solecki's rooted two-color
construction. All colors can also occur within radius one of the
exact witnesses, so the approximate degree of \(P_7\) and the
metrizability question remain open.

[Solecki, Theorem 9.3](https://arxiv.org/abs/1104.3950v3)
[Proof and independent reviews](https://github.com/the-omega-institute/trureturing-requests/issues/1293#issuecomment-7410684069)

## Approximate Ramsey degree four for the seven-vertex path

In Iyer's radius-one category the seven-vertex reflexive path has
approximate Ramsey degree four. The four robust first-discovery
orders give the lower bound for every common factor.

For the upper bound, let the underlying walk have values from zero
to six. Use the center value three on neutral positions. Lower and
upper episodes give excursions through the adjacent levels and
back to three. Put the two surjectivity spikes in the first two
runs. Additional excursions fit entirely in a pause at underlying
value two or four. The reduced witness shapes depend on the first
sign, whether the starting value is in an endpoint band, and the
number of alternations after the excursions in each run have been
padded to a common length.

A common factor repeats interval tours at rates that decrease with
interval length. Each quotient has a long range of attainable even
alternation counts. Finite van der Waerden synchronizes four shape
colors at suitable powers of two, one for each combination of
initial sign and endpoint status. Finite Ramsey synchronizes the
transition positions of the selected shapes and preserves the one
common factor. The argument handles arbitrary finite colorings of
epimorphisms. Finiteness for every path, as required by Iyer's
metrizability criterion, remains open.

[Proof and independent reviews](https://github.com/the-omega-institute/trureturing-requests/issues/1293#issuecomment-7411385429)

## Approximate Ramsey degree four for the eight-vertex path

The eight-vertex reflexive path also has approximate Ramsey degree
four in Iyer's closed radius-one category. A radius-one witness can
use spine states three and four between the left and right cluster
excursions. Refining every edge of the common factor supplies
additional inactive clusters, so each run has the same number of
excursions. A flexible position in every intervening gap lets its
spine word reach the prescribed switch count with the correct
parity.

Selecting both endpoint clusters when the underlying endpoint is
near one side, and placing the two surjectivity spikes in runs two
and three, leaves four canonical witness modes. Weighted interval
tours, finite van der Waerden, and common timing give four colors
for every finite coloring of epimorphisms. The four first-discovery
orders give the matching lower bound. Finiteness for every larger
path remains open.

[Proof and independent reviews](https://github.com/the-omega-institute/trureturing-requests/issues/1293#issuecomment-7412022081)
