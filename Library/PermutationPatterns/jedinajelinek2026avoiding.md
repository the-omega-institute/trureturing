---
bibkey: jedinajelinek2026avoiding
authors: Karolína Jediná and Vít Jelínek
year: 2026
title: Avoiding All Patterns Except One
doi: 10.48550/arXiv.2612.14788
url: https://arxiv.org/html/2612.14788v1#S5.p2.1
claim: "Section 5 asks for the probability of AO(A) = {0, 1, k} and its limit, and more generally for the limiting probability of AO(A) = X ∪ {k} for fixed finite X containing 0 and 1."
strata_touched:
  - D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps
license: CC-BY-4.0
triage: anchor
---

# Admissible overlaps in permutations

An integer $0\le j\le k$ is an admissible overlap of $A\in S_k$ when the
leftmost $j$ entries and the $j$ smallest entries, each read in position
order, induce the same permutation. Theorem 1.1 states that two
non-monotone permutations of the same size are co-shape-Wilf equivalent
if and only if their admissible-overlap sets agree.
[Definition](https://arxiv.org/html/2612.14788v1#S1.SSx1.p2.1) · [Theorem 1.1](https://arxiv.org/html/2612.14788v1#S1.Thmtheorem1)

## Verified locator

Karolína Jediná and Vít Jelínek, *Avoiding All Patterns Except One*,
arXiv:2612.14788v1, 9 December 2026. The question is in the second
paragraph of §5, “Concluding Remarks.”
[DOI](https://doi.org/10.48550/arXiv.2612.14788) · [Question passage](https://arxiv.org/html/2612.14788v1#S5.p2.1)

> For instance, what is the probability that a random permutation
> $A\in S_k$ satisfies $AO(A)=\{0,1,k\}$, and what can we say about its
> limit as $k$ tends to infinity? More generally, for a finite set $X$
> of non-negative integers containing both $0$ and $1$, what can we say
> about the limiting probability that a uniformly random $A\in S_k$
> satisfies $AO(A)=X\cup\{k\}$?

Section 5 cites Kim [14, Theorem 1.5] for the joint limiting probability
$1/(\ell!m!)$ of two fixed patterns of sizes $\ell$ and $m$ in the
prefix and smallest entries, respectively.
[Source discussion](https://arxiv.org/html/2612.14788v1#S5.p2.1) · [Kim reference](https://arxiv.org/html/2612.14788v1#bib.bib14)

## Formal result

For fixed finite $X\subseteq\mathbb N$ containing $0$ and $1$, let
$\ell=\max X$ and $a_n$ count the permutations with overlap set exactly
$X\cup\{n\}$. The canonical Lean theorem provides the finite recurrence
for every $n\ge\ell$ and proves
$\lim_{n\to\infty}a_n/n!=a_\ell/(\ell!)^2-\sum_{j>\ell}a_j/(j!)^2$.
[Lean result](../../D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.lean#L1698) · [Problem dossier](../../Problems/jedina-jelinek-2026-admissible-overlap-probabilities.md)
