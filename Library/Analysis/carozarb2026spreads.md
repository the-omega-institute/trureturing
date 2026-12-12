---
bibkey: carozarb2026spreads
authors: Yair Caro and Christina Zarb
year: 2026
title: Spreads of degrees in maximal d-degenerate graphs
doi: 10.48550/arXiv.2612.16300
url: https://arxiv.org/abs/2612.16300v1
claim: Problem 35 asks whether the normalized minimum spreads agree for every pair of parameters. The next paragraph conjectures a uniform additive bound.
strata_touched:
  - D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses
  - D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule
  - D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb
license: citation-only
triage: anchor
---

# Spreads of degrees in maximal $d$-degenerate graphs

## Verified locator

Yair Caro and Christina Zarb, arXiv:2612.16300v1 [math.CO], 10 December 2026.
Section 6 contains Proposition 34, Problem 35, and the unnumbered additive
conjecture immediately after Problem 35.
[Version record](https://arxiv.org/abs/2612.16300v1) ·
[DOI 10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300) ·
[Proposition 34](https://arxiv.org/html/2612.16300v1#Thmtheorem34) ·
[Problem 35](https://arxiv.org/html/2612.16300v1#Thmtheorem35) ·
[Additive conjecture](https://arxiv.org/html/2612.16300v1#S6.p4.1)

## Source statement

The graphs are finite, simple and undirected. The parameters are integers
$d\ge1$, $k\ge0$ and $n\ge d+1$. The $k$-spread is the maximum number of
vertices with degrees in $[a,a+k]$ over nonnegative integer $a$. Both
endpoints are included, so the window has $k+1$ integer values and $k=0$
gives the largest degree multiplicity. A $d$-degenerate graph has a vertex
of degree at most $d$ in every nonempty subgraph, with degree measured in
that subgraph. Testing induced subgraphs suffices because deleting edges
can only lower degrees. Edge-maximality means that adding any missing edge
on the same vertex set destroys $d$-degeneracy. A $d$-tree starts with $K_d$
and adds each new vertex adjacent to exactly the vertices of an existing
$d$-clique. $\operatorname{MD}(n,d,k)$ and $\operatorname{MT}(n,d,k)$
minimize the spread over these respective classes at order $n$.
[Definitions in §1](https://arxiv.org/html/2612.16300v1#S1) ·
[Saturated orders in Lemma 5](https://arxiv.org/html/2612.16300v1#Thmtheorem5) ·
[$d$-tree definition](https://arxiv.org/html/2612.16300v1#S2.SS2.p4.1)

Theorem 17 establishes the normalized $\operatorname{MD}$ limit.
Proposition 34 establishes existence of the normalized $\operatorname{MT}$
limit by gluing along a $d$-clique and applying Fekete's lemma. Corollary 32
gives equality when $d\le4$, $k=0$, or $k\ge d-1$, leaving
$d\ge5$ and $1\le k\le d-2$ for Problem 35. Theorem 31 proves an
all-orders additive bound of $2d$ for $k\ge d-1$.
[Theorem 17](https://arxiv.org/html/2612.16300v1#Thmtheorem17) ·
[Theorem 31](https://arxiv.org/html/2612.16300v1#Thmtheorem31) ·
[Corollary 32](https://arxiv.org/html/2612.16300v1#Thmtheorem32) ·
[Proposition 34](https://arxiv.org/html/2612.16300v1#Thmtheorem34)

## Literature search

The primary text checked here is the saved arXiv v1 HTML. The bounded
search recorded for issue #43542 through 12 December 2026 reports checking
the v1 TeX and HTML and finding only v1 on arXiv. It covered
Caro–West's repetition-number paper, the two
Caro–Škrekovski–Zarb companion preprints, Hall's prescribed-difference
theorem and its cyclic scheduling antecedents. The recorded search
reports zero citations in DataCite, OpenAlex and OpenCitations, with
inconclusive results from Semantic Scholar and Google Scholar. Its
GitHub search included open and closed issues and pull requests.
The screen located no earlier exact settlement of either full statement.
Publication priority and the completeness of citation indexing remain
unverified.
[Issue #43542](https://github.com/the-omega-institute/trureturing/issues/43542) ·
[Caro–West](https://doi.org/10.37236/96) ·
[September companion](https://arxiv.org/abs/2609.19762v1) ·
[October companion, Problem 53](https://arxiv.org/html/2610.11395v1#Thmtheorem53) ·
[Cyclic formulation](https://arxiv.org/html/2605.16478v2#S1) ·
[DataCite](https://api.datacite.org/dois/10.48550/arXiv.2612.16300) ·
[OpenAlex](https://openalex.org/W7250277394) ·
[OpenCitations](https://api.opencitations.net/index/v2/citation-count/doi:10.48550/arXiv.2612.16300)

## Related dossiers

`CaroZarb.mt_le_md_add` states the uniform upper bound
$\operatorname{MT}(n,d,k)\le\operatorname{MD}(n,d,k)+\max\{2d-1,0\}$
for all natural $n,d,k$, using natural-number subtraction in Lean.
When $n<d$, the $d$-tree class is empty and the natural infimum of the
empty set is zero, so $\operatorname{MT}(n,d,k)=0$.
For $d\le n$, both infima are attained and the separate inclusion bound
`CaroZarb.md_le_mt` gives $\operatorname{MD}(n,d,k)\le\operatorname{MT}(n,d,k)$,
yielding the two-sided comparison in that range.
At $n=d$ both classes consist of the complete graph. At $d=0$ both
optima equal $n$. `CaroZarb.exists_normalized_limits` states existence
and equality of the normalized limits for every natural $d$ and $k$.
The common limit at $d=0$ is $1$.
[Lean owner](../../D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.lean) ·
[Uniform additive conjecture](../../Problems/caro-zarb-2026-uniform-additive-conjecture.md) ·
[Problem 35](../../Problems/caro-zarb-2026-problem-35.md)
