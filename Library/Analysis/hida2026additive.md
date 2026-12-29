---
bibkey: hida2026additive
authors: Takanori Hida
year: 2026
title: "An Additive Variant of the Game Euclid"
doi: 10.5281/zenodo.24474166
url: https://math.colgate.edu/~integers/aag5/aag5.pdf
claim: "Theorem 3(i) gives a necessary rational-affine condition for nonterminal points of E outside the rational plane. Section 4 asks about measurability and positive planar measure, relative density, and injectivity and surjectivity of infinite digit coding."
strata_touched:
  - D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation
  - D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure
license: citation-only
triage: anchor
---

# Hida's additive variant of the game Euclid

Takanori Hida, *Integers* **26** (2026), article G5, published
23 November 2026.

## Verified locator

- DOI: 10.5281/zenodo.24474166
- URL: https://math.colgate.edu/~integers/aag5/aag5.pdf

- [p. 2, legal move rule](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=2)
- [p. 13, real domain and reduction modulo one](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=13)
- [pp. 14–15, definition of $E$ and the grouped recurrence in Theorem 3 and its proof](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=14)
- [pp. 16–17, weak increase of the digits](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=16)
- [p. 18, Example 1(iii)](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=18)
- [§4, p. 19, location of the four questions tracked here](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=19)

## Source statements

The real initial domain is $X_{\mathbb R}=\{(x,y)\in\mathbb R^2:0\le y\le x<1\}$.
The set $E$ consists of starts from which every legal play terminates.
Removing $\mathbb Q^2$ excludes exactly the pairs with two rational
coordinates. The terminal points of $E\setminus\mathbb Q^2$ are $(x,0)$
with $0<x<1$ irrational. [pp. 13–14](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=13)

From a nonterminal pair $(x_i,x_{i+1})$, every play reaches the same next
grouped pair $(x_{i+1},x_{i+2})$, where
$a_i=\lceil(1-x_i)/x_{i+1}\rceil$ and
$x_{i+2}=x_i+a_ix_{i+1}-1$. The grouped orbit reaches a zero second coordinate
after finitely many steps exactly for starts in $E$, counting zero steps
on the terminal edge. On $X_{\mathbb R}\setminus E$, all new remainders satisfy
$0<x_{i+2}<x_{i+1}$ and the positive digits are weakly increasing.
[Theorem 3 proof, pp. 14–15](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=14) ·
[pp. 16–17](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=16)

Theorem 3(i) places each nonterminal point of $E\setminus\mathbb Q^2$ on a
line $r_1x+r_2y=1$ with positive rational coefficients. Example 1(iii)
exhibits a nonterminating point satisfying the theorem's coefficient
conditions. The line containment and the terminal edge are already in
the paper and provide the starting point for the measure question.
[Theorem 3](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=14) ·
[Example 1(iii)](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=18)

## Four questions tracked here

Section 4 asks other questions as well. The four tracked here appear on
[p. 19](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=19). The linked
comments record the public candidate answers.

- **Surjectivity.** Does every weakly increasing infinite sequence of
  positive integers occur as the code of a start in
  $X_{\mathbb R}\setminus E$? The issue answer rules out the all-ones
  sequence. [#47795](https://github.com/the-omega-institute/trureturing/issues/47795#issuecomment-8150142379)
- **Planar measure.** Is $E\setminus\mathbb Q^2$ Lebesgue measurable and
  of positive planar measure? The issue answer gives measurability and
  zero measure. [#47797](https://github.com/the-omega-institute/trureturing/issues/47797#issuecomment-8150392274)
- **Injectivity.** Can two distinct starts in $X_{\mathbb R}\setminus E$
  have the same infinite code? The issue answer gives distinct starts
  with code $4,16,64,\ldots$. [#47799](https://github.com/the-omega-institute/trureturing/issues/47799#issuecomment-8150559605)
- **Relative density.** Is $E\setminus\mathbb Q^2$ dense in the
  Euclidean topology relative to $X_{\mathbb R}$? The issue answer is
  yes. [#47804](https://github.com/the-omega-institute/trureturing/issues/47804#issuecomment-8151208309)

## Source search log

- The surjectivity preregistration records a full-paper read, a check
  of prior literature including Garrity's triangle algorithm, and
  searches of GitHub code, issues, and PRs. It reports no dedicated
  answer in that scope. OpenAlex and Semantic Scholar rate-limited
  the queries. [#47795 preregistration](https://github.com/the-omega-institute/trureturing/issues/47795)
- The measure preregistration records checks of the paper, related
  maps, the pinned library, and the live issue and PR index. It
  reports no explicit answer in that scope and identifies standard
  affine-line nullity and countable unions as applicable tools.
  OpenAlex rate-limited the query and the Semantic Scholar and
  zbMATH follow-up was incomplete. [#47797 preregistration](https://github.com/the-omega-institute/trureturing/issues/47797)
- The injectivity preregistration records two source and repository
  screens. They report no exact answer and identify a different
  recurrence in the related continued-fraction literature. Citation
  service coverage was incomplete. [#47799 preregistration](https://github.com/the-omega-institute/trureturing/issues/47799)
- The density preregistration records a check of the exact question
  and Theorem 3, a scoped literature search, and a live repository
  search. It reports no exact answer in that scope. Rate limits and
  timeouts left forward-citation coverage incomplete.
  [#47804 preregistration](https://github.com/the-omega-institute/trureturing/issues/47804)

The 28 December 2026 follow-up recorded that the journal and Zenodo PDFs
matched byte for byte. Zenodo listed one published version and the check
located no correction or withdrawal. Targeted zbMATH searches returned
Hida's paper, the inspected arXiv results yielded no subsequent match,
and the OpenAlex record reported zero indexed citations. The exact-title
GitHub search found the four preregistrations. Searches for Hida and the
individual issue references found no overlapping PRs, and the screen
of repository snapshot `82059f410e6210774db0625fb7015278c3a38082` found no
relevant source match.

The follow-up found no independent subsequent publication answering
these questions within its search scope. The four linked issue comments
already contain public answer claims. Rate limits, indexing gaps, and
unsuccessful general web searches leave publication priority undetermined.
[Zenodo versions](https://zenodo.org/api/records/24474166/versions) ·
[zbMATH](https://zbmath.org/8290056) ·
[OpenAlex](https://openalex.org/W7238780845)
