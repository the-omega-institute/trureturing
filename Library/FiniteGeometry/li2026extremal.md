---
bibkey: li2026extremal
authors: Shitao Li, Yang Li, Gaojun Luo
year: 2026
title: Extremal character spectra of finite projective systems
doi: null
url: https://arxiv.org/html/2610.42006v1#S5.Thmtheorem1
claim: "Problem 5.1 asks for the necessity of n-r+1 < 2^(k-r+1) for full character spectra in the remaining range 2 <= r <= k-2."
strata_touched:
  - D5/S3/Observer/Linear/ObservationRankSubmodularity
  - D5/S3/Combinatorics/Orthogonality/GaussianSubspaceCount
license: citation-only
triage: anchor
---

# Extremal character spectra of finite projective systems

## Verified locator

Problem 5.1 in arXiv:2610.42006v1 (30 October 2026) asks whether an
$r$-FCS projective system of rank $k$ and total multiplicity $n$ can exist
when $n-r+1\ge 2^{k-r+1}$ in the range $2\le r\le k-2$.
The carrier is a spanning multiset of projective points over any finite
field $\mathbb F_q$, with positive integer multiplicity per supported
point. Its character function is the mass on a flat. The complementary
character subtracts that mass from $n$. The interval bound is attained
exactly when all masses $0,1,\ldots,n-r$ occur on codimension-$r$ flats.
[Problem 5.1](https://arxiv.org/html/2610.42006v1#S5.Thmtheorem1) ·
[Conjecture 1](https://arxiv.org/html/2610.42006v1#Thmconjecture1) ·
[Paper and version history](https://arxiv.org/abs/2610.42006)

## Source results and scope

Theorem 2.2 cites Alderson's ordinary full weight spectrum theorem for
$r=1$. Theorem 1.2(i) proves sufficiency of the strict threshold for
all $1\le r\le k\le n$, by applying Proposition 3.2 to a rank-$k-r+1$
system of size $n-r+1$. Proposition 3.3 proves necessity when all
character witnesses are hyperplanes of one projective $(k-r)$-flat
with $r-1$ occurrences outside it. Theorem 1.2(ii) solves the point case
$r=k-1$, and Remark 3.4 proves the unrestricted line case $(k,r)=(4,2)$.
The paper also treats $r=k$ by the empty-flat convention. Its general
Conjecture 1, with no common-flat hypothesis, is the explicit target
of Problem 5.1.
[Theorem 2.2](https://arxiv.org/html/2610.42006v1#S2.Thmtheorem2) ·
[Theorem 1.2](https://arxiv.org/html/2610.42006v1#S1.Thmtheorem2) ·
[Proposition 3.2](https://arxiv.org/html/2610.42006v1#S3.Thmtheorem2) ·
[Proposition 3.3](https://arxiv.org/html/2610.42006v1#S3.Thmtheorem3) ·
[Remark 3.4](https://arxiv.org/html/2610.42006v1#S3.Thmtheorem4) ·
[Alderson, *A note on full weight spectrum codes*, arXiv:1807.11798v4](https://arxiv.org/abs/1807.11798v4)

The rank descent in the problem dossier proves the missing implication
in ordinary mathematics from the spanning and fullness hypotheses.
With $d=k-r$, $N=n-r$, a mass-$N$ rank-$d$ subspace is spanned by its
occurrences. For a supported rank-$e$ subspace of mass $m$, intersecting
with an independently chosen rank-$d$ subspace of mass $m-1$ and
extending the support of that intersection gives a supported rank-$(e-1)$
subspace of mass at least $2m-N-2$. The terminal zero subspace forces
$N\le 2^{d+1}-2$. Combining this with the source's sufficient condition
yields the full criterion. Formalization and independent verification
are pending. [Proof](../../Problems/li-li-luo-full-projective-character-spectrum.md#route)

## Literature and repository coverage

The arXiv abstract page lists only v1, dated 30 October 2026, and its DOI
metadata describes registration as pending. Direct
requests for v2 and v3 returned HTTP 404. The arXiv API search for
`ti:"character spectra"` and `all:"full character spectrum"` each
returned only arXiv:2610.42006v1. The exact author queries
`au:"Shitao Li" AND (all:projective OR all:spectrum)`,
`au:"Gaojun Luo" AND (all:"weight spectrum" OR all:"character spectrum")`
and `au:"Yang Li" AND (all:"character spectrum" OR all:"projective system")`
returned the same target and earlier papers on other topics. Queries for
`all:"support weight spectrum"` and `all:"generalized weight spectrum"`
returned zero entries. Coverage was checked against the arXiv index as
accessed on 1 December 2026.
[Version history](https://arxiv.org/abs/2610.42006) ·
[arXiv search](https://arxiv.org/search/?query=full+character+spectrum&searchtype=all)

The latest-update queries for Shitao Li, Gaojun Luo and the coauthor
combination Yang Li with either of the other authors were checked through
the first 15 results per query, covering all returned entries updated
after the source date. Their later articles concern generalized Steiner
systems, impure and pure quantum locally recoverable codes, and perfect
hashing. The abstracts of those later results concern different
extremal criteria. The target itself remains listed as v1 in these
queries. [Generalized Steiner systems](https://arxiv.org/abs/2611.26226) ·
[Optimal impure quantum LRCs](https://arxiv.org/abs/2611.25859) ·
[Perfect hashing](https://arxiv.org/abs/2611.08230) ·
[Plotkin-optimal pure quantum LRCs](https://arxiv.org/abs/2611.05335)

The broader `all:"full weight spectrum"` query returned six results.
Alderson's v4 concerns the ordinary Hamming weight case. Alderson and
Morine's v3 concerns coordinate-wise weight functions. Castello,
Polverino and Zullo classify full weight spectrum one-orbit cyclic
subspace codes. Shi and Song's 2025 paper uses an $r$-FWS notion on
those codes,
and the November 2026 paper by Shi and Özbudak solves an equivalence
question for those cyclic orbit codes. Castello, Santonastaso and
Scotti study nonzero rank weights in rank-metric codes. These are
different spectra, and no result in their abstracts identifies the
codimension-$r$ support spectrum of arbitrary spanning projective
multisets. [Alderson and Morine](https://arxiv.org/abs/2207.08031v3) ·
[Castello, Polverino and Zullo](https://arxiv.org/abs/2405.19911) ·
[Shi and Song](https://arxiv.org/abs/2506.13418) ·
[Shi and Özbudak](https://arxiv.org/abs/2611.04947) ·
[Rank-metric codes](https://arxiv.org/abs/2512.13162)

Repository text search across Problems, Library, D5 and Blueprint
found no pre-existing exact projective-character-spectrum target or
matching arXiv identifier. GitHub issue and PR searches by the identifier
returned no indexed duplicates, and a Li–Li–Luo title search found the
registered issue #36788. The related frozen motivation modules concern
rank submodularity and binary subspace counts. Neither states the full
spectrum threshold.
[Issue #36788](https://github.com/the-omega-institute/trureturing/issues/36788) ·
[Rank submodularity](../../D5/S3/Observer/Linear/ObservationRankSubmodularity.lean) ·
[Subspace counts](../../D5/S3/Combinatorics/Orthogonality/GaussianSubspaceCount.lean)

The checked literature supports the scope of the prospective resolution
of the registered question. OpenAlex returned HTTP 429, and the Google
search response required a browser interstitial. Those services supplied
no usable later-literature results. Abstract checks of nearby articles
do not exhaust their full texts. Global novelty and publication priority
remain unverified.
