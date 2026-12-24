---
bibkey: akhterjamiltomescu2015extremal
authors: Naveed Akhter, Muhammad Kamran Jamil, Ioan Tomescu
year: 2015
title: Extremal k-apex Trees for Randic Index
doi: 10.48550/arXiv.1512.02127
url: https://arxiv.org/abs/1512.02127v1
claim: "Conjecture 1 proposes the bound R(G) ≤ n/2 − (5 − 2√6)/6 for every connected simple k-apex tree of order n ≥ 4k − 1 with k ≥ 2, with equality exactly for the stated degree profile."
strata_touched:
  - D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation
license: citation-only
triage: anchor
---

# The proposed Randić bound for k-apex trees

## Verified locator

The source is arXiv:1512.02127v1. The introduction on pp. 1–2 fixes the graph class, induced deletion and the edge-sum Randić convention. Section 2 defines the equality family on p. 4 and states Conjecture 1 on p. 5. The submission record lists v1 and has no journal reference. [DOI](https://doi.org/10.48550/arXiv.1512.02127) · [Version 1 record](https://arxiv.org/abs/1512.02127v1) · [Definitions](https://arxiv.org/pdf/1512.02127v1#page=2) · [Equality family](https://arxiv.org/pdf/1512.02127v1#page=4) · [Conjecture 1](https://arxiv.org/pdf/1512.02127v1#page=5)

## Definitions and statement

The ambient graphs are finite, simple and connected. A graph is a $k$-apex tree when some $k$-element vertex set induces a tree on its complement and every smaller vertex deletion fails to leave a tree. Each unordered edge $uv$ contributes $1/\sqrt{d_G(u)d_G(v)}$ to $R(G)$, using its endpoint degrees in the original graph. An edge is asymmetric if its endpoint degrees differ.

For each integer $k\ge2$ and each order $n\ge4k-1$, the conjecture asserts
$$
R(G)\le n/2-(5-2\sqrt6)/6
$$
for all $k$-apex trees $G$ of order $n$. Equality is asserted exactly for members of $\widetilde{\mathcal G}_k^n$. Within the stated class and order, membership means that every degree belongs to $\{2,3\}$ and exactly two edges are asymmetric.

## Related literature

Lu and Gao's sharp ordinary Randić bounds address the single-deletion case. The same authors as the preprint studied Zagreb indices in their 2016 paper and list the Randić index for further work in §4. The Randić attribution in Akhter and Yasin's 2020 eccentricity paper points to that Zagreb paper as reference [7]. [Lu–Gao](https://doi.org/10.1007/s10910-006-9089-6) · [Zagreb paper](https://www.scientificbulletin.upb.ro/static/pdfs/fullf69_994352.pdf) · [Eccentricity paper](https://doi.org/10.30538/psrp-odam2020.0023)

Ali et al. list ordinary Randić among bond incident degree indices. Their Theorems 1 and 2 require strict monotonicity under edge addition, which fails for this index. Adding an edge to turn $P_3$ into $K_3$ increases it, whereas adding a diagonal to $C_4$ decreases it. Their zeroth-order Randić corollaries concern vertex sums. Tomescu's 2022 result concerns minima of vertex-degree sums for $k$-apex unicyclic graphs. [Ali et al.](https://doi.org/10.1155/2021/4349074) · [Tomescu](https://doi.org/10.26493/2590-9770.1364.48b)

The bounded literature screen found no matching proof, refutation or correction. The available abstract and references of Liu, Tomescu and Liu give no explicit settlement of this conjecture. Their full theorem text and publication priority remain unverified. [Liu–Tomescu–Liu](https://doi.org/10.1016/j.dam.2020.08.024) · [Literature screen](https://github.com/the-omega-institute/trureturing/issues/44934)
