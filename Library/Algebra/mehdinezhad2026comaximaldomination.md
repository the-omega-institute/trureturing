---
bibkey: mehdinezhad2026comaximaldomination
authors: Elham Mehdi-Nezhad
year: 2026
title: "Domination and maximal intersecting families in comaximal graphs of commutative rings"
doi: 10.48550/arXiv.2611.08022
url: https://arxiv.org/abs/2611.08022v1
claim: "Problem 7.4 asks for the domination number of the reduced comaximal graph of finite lattices whose maximal ideals are not all prime."
strata_touched:
  - D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination
  - D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting
license: citation-only
triage: anchor
---

## Verified locator

DOI: 10.48550/arXiv.2611.08022

Source: https://arxiv.org/abs/2611.08022v1

[Versioned paper](https://arxiv.org/pdf/2611.08022v1), §6 and §7,
Problem 7.4 on page 11 of the 12-page preprint.

> Determine $\gamma(\mathcal{G}(L))$ for finite lattices whose maximal ideals are not all prime.

Section 6 defines an ideal as a nonempty downset closed under finite joins.
It defines the radical as the intersection of the maximal proper ideals.
The reduced graph omits the radical and the top element. Distinct vertices
are adjacent precisely when their join is top. Lemma 6.1 realizes all
nonempty proper coatom types under primeness, and Theorem 6.2 uses that
realization for its type-graph description. Remark 6.3 gives the nonprime
diamond example with domination number one.

## §7.2 exact source locator

In arXiv:2611.08022v1, §7, Problem 7.2 asks:

> Determine $i(\mathfrak T_k[w])$ for $w(A)=c\prod_{j\in A}t_j$ with $c,t_1,\dots,t_k>0$, when some $t_j$ are smaller and some larger than $1$.

Definition 2.2 takes $k\ge2$ and uses the nonempty proper subsets of $[k]$.
For positive real weights, §4 defines $i$ as the minimum total weight over
inclusion-maximal intersecting families of those subsets. Problem 7.2 allows
coordinates equal to $1$ alongside the two strict inequalities. Theorem 4.4
and Proposition 6.5 cover the two unmixed regimes.
[Problem 7.2 in the versioned paper](https://arxiv.org/html/2611.08022v1#S7.Thmtheorem2)

## §7.2 literature check

The preregistration for #27974 reports a partial screen that located no
settlement of the mixed-weight minimum. The arXiv abstract listed only v1,
and the TeX was read. The finite-ring and comparison sections of the
companion preprint (arXiv:2611.07992v1) yielded automorphism, isomorphism,
and domination results without an answer to Problem 7.2. The main theorems
and closing problems checked in Wu–Feng (arXiv:2606.26521v1,
2607.26871v1, and 2608.29512v1) concern maximization or impose bias
restrictions and do not supply the arbitrary mixed-coordinate minimum.

The dedicated arXiv full-text search for the exact identifier returned
only the source paper. Broader arXiv queries, MathOverflow, Zenodo,
and repository or index searches yielded no matching settlement within
the screened records. The limited Crossref title search identified no
journal version, and no journal version was read. OpenAlex and Semantic
Scholar supplied no citation sets because of quota or rate limits.
General web searches supplied no usable evidence of coverage. The
AFTD and CoPEER checks were limited to indexes or metadata because their
program source was not opened.

**Unread and unresolved (`ASSUMED-UNVERIFIED`).** The full texts of
Fishburn–Frankl–Freed–Lagarias–Odlyzko (DOI 10.1137/0607009) and
Nitzan–Paroush (DOI 10.2307/2526438), and the Zhang–Chan article and
Supporting Information A (DOI 10.1111/biom.13679), were unavailable.
Shapley–Grofman (DOI 10.1007/BF00118940), Dietrich (DOI
10.1007/s00355-006-0094-2), and the Frankl–Tokushige book were not
independently reread. Whether any of these sources gives the formula
or implies it as a direct special case remains unresolved. Novelty
remains uncertified.
