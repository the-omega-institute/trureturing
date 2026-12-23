---
slug: lewis-won-conjecture-2-4
bibkey: lewis2026crossword
doi: 10.48550/arXiv.2609.03081
url: https://arxiv.org/abs/2609.03081v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24.result
---

# Lewis–Won Conjecture 2.4 on sparse crossword grids

## Problem

For an \(n\)-by-\(n\) crossword grid \(G\) with \(k=o(n)\) black cells, Lewis and Won conjecture
that the number of complete non-attacking rook placements is at most
\(B(n,k)=(n/2)^{4k}(n-3k)!\), and that “this bound is achieved asymptotically for some G.”
A complete placement meets each maximal horizontal and vertical white run exactly once.
The upper bound is eventual along every sparse integer sequence. Asymptotic attainment means there
exists a sequence of grids whose counts divided by the reference count tend to one.
[Author v1, §2, printed p. 6](https://arxiv.org/pdf/2609.03081v1#page=6) ·
[Preregistration #44077](https://github.com/the-omega-institute/trureturing/issues/44077)

## Motivation

The reference count compares all choices of the black cells in the sparse regime.
A ratio estimate for the maximum identifies when the upper bound is asymptotically attained.

## Gap

The upper bound must control all sparse boards, including boards with several black cells on
one line or with black cells on the boundary. The lower bound must retain the contributions
of compatible special matchings to recover the quadratic coefficient.

## Route

Let \(M(n,k)\) denote the maximal count and \(C(n,k)\) the centered-diagonal count.
For \(n>0\) and \(4096k\le n\), the proof gives

$$
-4k^2/n-159k^3/n^2
\le \log(C/B) \le \log(M/B)
\le -4k^2/n+904k^3/n^2.
$$

The finite maximizer exists throughout the window. The all-white case has count \(n!\).
At \(n=k=0\), the empty board has one complete placement, and both ratios equal one
with \(B(0,0)=0!=1\).
For the upper estimate, partition placements by a partial matching of maximal white runs
on special rows and columns, meaning lines containing black cells. Each run is a vertex,
and each rook at an intersection of two such runs gives an edge. Bound the nested choices
for single-interior-black lines, sum over special matchings and absorb the remaining line
factors using the word and line deficits. For the lower estimate, count the empty matching
on the centered diagonal and bound the compatibility-weighted sum of the other matchings.

When \(k=o(n)\), the upper error is eventually smaller than the quadratic loss for
positive \(k\). If \(k^2/n\to q\) is finite, the cubic error vanishes and both ratios tend
to \(e^{-4q}\). The upper logarithmic bound forces \(k^2/n\to0\) if the maximal ratio
tends to one. Thus under \(k=o(n)\), the maximal ratio tends to one exactly when
\(k=o(\sqrt n)\).
At \(k=\lfloor\sqrt n\rfloor\) both ratios tend to \(e^{-4}\).
The centered diagonal with \(k=\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor\) attains ratio one
with black-cell count tending to infinity.

## Falsifier

A sparse sequence carrying boards that exceed the proposed count infinitely often
would contradict the upper clause. A sequence with \(k=o(n)\) whose maximal ratio tends
to one while \(k/\sqrt n\) fails to tend to zero would contradict the sharp boundary.

## Evidence

The Lean result uses boards represented by their white cells. It quantifies over all
boards of the specified black-cell count in the eventual upper clause and gives an
existential dependent family of boards for asymptotic attainment.
[Lean owner](../D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24.lean) ·
[Pinned Library note](../Library/Combinatorics/lewis2026crossword.md)

## Triage

Tier 1 named conjecture. The saved preregistration and targeted project searches
identified existing work on other questions from the paper. The bounded literature
record does not establish publication priority for Conjecture 2.4.
[Preregistration #44077](https://github.com/the-omega-institute/trureturing/issues/44077)

## ASSUMED-UNVERIFIED

The bounded literature search supplies no publication-priority claim.
