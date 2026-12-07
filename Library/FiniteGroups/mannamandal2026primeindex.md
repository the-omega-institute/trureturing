---
bibkey: mannamandal2026primeindex
authors: "Pallabi Manna and Santanu Mandal"
year: 2026
title: "On the prime index elements graph of finite groups"
doi: 10.48550/arXiv.2611.27642
url: https://arxiv.org/pdf/2611.27642v1#page=15
claim: "Problem 7.10 asks whether the Sylow bounds (H1) and (H2) jointly suffice for Hamiltonicity, whether (H1) implies (H2), and whether a Hamiltonian path forces a Hamiltonian cycle."
strata_touched:
  - D5/S3/Combinatorics/Graph/Walks/HamiltonianClosure
  - D5/S3/FiniteGroups/StructureGraphs/MannaMandalSylowBoundsRefutation
  - D5/S3/FiniteGroups/StructureGraphs/PrimeIndexHamiltonicityRefutation
license: CC-BY-4.0
triage: anchor
---

# Manna–Mandal on prime index elements graphs

## Verified locator

DOI [10.48550/arXiv.2611.27642](https://doi.org/10.48550/arXiv.2611.27642).
Version 1 was submitted 20 November 2026 and is licensed CC BY 4.0.
Problem 7.10 is in §7.4, printed p. 15. The graph definition is on p. 1,
the quotient and product description are on pp. 3–4, the H1 and H2
formulas are on p. 13, and the two Hamiltonicity theorems are on p. 14.
[Version record](https://arxiv.org/abs/2611.27642v1) ·
[Versioned PDF](https://arxiv.org/pdf/2611.27642v1) ·
[Problem 7.10](https://arxiv.org/pdf/2611.27642v1#page=15)

## Source comparison

For a finite nilpotent group $K$ of odd order, Problem 7.10 asks:

1. Do (H1) and (H2) for every prime $p$ dividing $|K|$ suffice for a
   Hamiltonian cycle in $\Gamma(K\times\mathbb{Z}_2)$?
2. Does (H1) imply (H2), as it does for abelian Sylow subgroups in the
   proof of Corollary 7.8(iii)?
3. Does $\Gamma(K\times\mathbb{Z}_2)$ always have a Hamiltonian cycle
   when it has a Hamiltonian path?

For each such $p$, write $P$ for the Sylow $p$-subgroup and
$m_p=|K|/|P|$. Condition (H1) is $N_p(P)\le 2m_p$, where $N_p(P)$
counts order-$p$ subgroups. Condition (H2) is
$c_P(C)\le 2\varphi(|C|)m_p-1$ for each nontrivial cyclic $C\le P$,
where $c_P(C)$ counts cyclic overgroups in $P$ in which $C$ is maximal.
[Conditions in §7.3](https://arxiv.org/pdf/2611.27642v1#page=13)

Definition 1.1 gives prime-index containment of generated cyclic subgroups.
Section 2.4 describes the independent generator classes, and Lemmas 2.11
and 2.12 identify the rooted trees for Sylow factors and their Cartesian
product for nilpotent groups. Lemma 7.4(ii) turns a quotient cut into a
necessary component bound for Hamiltonicity. Theorem 7.6 applies the bound
to a single Sylow coordinate, and Theorem 7.7 gives sufficiency with a
cyclic complement to one potentially noncyclic Sylow subgroup.
[Quotient](https://arxiv.org/pdf/2611.27642v1#page=3) ·
[Product](https://arxiv.org/pdf/2611.27642v1#page=4) ·
[Hamiltonicity](https://arxiv.org/pdf/2611.27642v1#page=14)

The first-question refutation uses $K=C_3^4\times C_5^2$ and a cut
involving both noncyclic Sylow factors. The second-question refutation
uses the direct product of an algebra group of order 729 and a cyclic
group of order 23. The Lean definitions quantify over Sylow subgroups
and express maximality by the coatom predicate inside the cyclic
overgroup. The path-to-cycle question is separate from both results.
[First-question dossier](../../Problems/manna-mandal-prime-index-hamiltonicity.md) ·
[Second-question dossier](../../Problems/manna-mandal-2026-sylow-bounds.md) ·
[Issue #36851](https://github.com/the-omega-institute/trureturing/issues/36851)

## Literature search

T. Anitha and R. Rajkumar introduced the element graph in *Prime index
elements graph of a group*, *Communications in Algebra* 51(3) (2023),
1250–1263. The volume and pagination were checked in Crossref and the
attribution against Definition 1.1 of Manna–Mandal. The publisher page
returned HTTP 403. [Anitha–Rajkumar](https://doi.org/10.1080/00927872.2022.2133135) ·
[Manna–Mandal, printed p. 1](https://arxiv.org/pdf/2611.27642v1#page=1)

For the window from 21 November through 1 December 2026 inclusive, the
arXiv API returned zero results for each of the independent searches
for the phrase “prime index elements graph” and the identifier
“2611.27642”. Including 20 November returned the source itself as the
only result for the combined query. The arXiv version record listed
only v1. The Crossref title-and-author query over the later window
returned one unrelated result and no matching record. A DataCite DOI
relation query returned zero records naming the source DOI. An API
search of MathOverflow for “prime index elements graph” from
21 November returned zero items. OpenAlex search and Semantic Scholar
citation lookup returned HTTP 429. These results bound the search for a
later settlement of Problem 7.10 and leave publication priority
unverified. [arXiv version record](https://arxiv.org/abs/2611.27642) ·
[arXiv search API](https://export.arxiv.org/api/query) ·
[Crossref API](https://api.crossref.org/works) ·
[DataCite API](https://api.datacite.org/dois)
