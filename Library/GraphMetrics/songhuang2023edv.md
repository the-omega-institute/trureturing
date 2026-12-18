---
bibkey: songhuang2023edv
authors: Rui Song, Qiongxiang Huang
year: 2023
title: A Relation on Trees and the Topological Indices Based on Subgraph
doi: 10.46793/match.89-2.343S
url: https://arxiv.org/abs/2207.03357v1
claim: "Problem 5.1 asks whether a tree is DEDV if and only if every tree obtainable by branch-exchange transformation is isomorphic to it."
strata_touched:
  - D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation
license: citation-only
triage: anchor
---

# Song–Huang, edge division vectors and branch exchange

## Verified locator

MATCH Communications in Mathematical and in Computer Chemistry 89(2), 343–370
(2023). Problem 5.1 is on printed page 364 (PDF leaf 22). The same question
appears on page 17 of arXiv:2207.03357v1.
[Journal DOI](https://doi.org/10.46793/match.89-2.343S) · [Preprint v1](https://arxiv.org/abs/2207.03357v1) · [Preprint PDF](https://arxiv.org/pdf/2207.03357v1) · [Journal PDF](https://web.archive.org/web/20230520180607id_/https://match.pmf.kg.ac.rs/electronic_versions/Match89/n2/match89n2_343-370.pdf)

## Source statement and definitions

Section 2 counts each undirected edge once, in the coordinate indexed by
the smaller component order after deleting that edge. A DEDV tree is
determined up to graph isomorphism by this edge division vector among trees
of the same order.

Definition 3.1 chooses distinct anchors u and v, possibly nonadjacent,
and any subsets of neighboring branch roots off their unique connecting path.
The sums of the orders of the selected components must agree. Each component
is reattached at the opposite anchor. Empty selections on both sides give
the identity. The equation (1) final index typo is resolved by the
definition, Figure 2 and the edge bijection in Lemma 3.1. Section 4 and
Lemma 4.1 interpret the obtainable trees by finite sequences, including
the zero-step sequence, and compare them by graph isomorphism.

Problem 5.1 asks whether being DEDV is equivalent to the obtainable
trees all being isomorphic to the original tree. Lemma 3.1 provides the
EDV-preservation implication used for the necessity direction.

## Prior work and scope

Equiseparability uses the same fixed-order cut histogram.
Vukičević–Gutman (2004), Theorems 1–2, show that almost all trees and
chemical trees have equiseparable mates. Stanić (2006), sections 2–3,
studies enumeration and diameters of equiseparability classes. Its Figure 3
has diameter gap four at order 17, distinct from the witnesses of this
refutation, whose diameters are ten and nine.
[Separation sequences](https://www.jstage.jst.go.jp/article/jccj/3/3/3_3_109/_pdf) · [Stanić](https://doi.org/10.2298/0350-13020693029S)

Cheng, Mukherjee, Przytycki, Wang and Yang, Osaka J. Math. 56 (2019),
661–674, section 3, Figure 8, exhibit an obstruction to generation by
pairwise exchange for rooted plucking polynomials. The displayed
19-vertex examples have unique centroid roots. Transporting their
balanced child-branch exchanges to the unrooted rule gives disconnected
EDV classes. Each of the two orbits has two isomorphism classes, so this
obstruction concerns generation of a fiber. The singleton orbit condition
of Problem 5.1 is a more specific question.
[Cheng et al., Figure 8](https://arxiv.org/pdf/1702.02004#page=8)

Su–Tang–Deng (2023) study distinguishing double starlike trees by Randić
indices. Ashrafi–Yousefi (2007), Theorem 1.2, characterize equiseparability
by precisely the smaller-side histogram.
[Su–Tang–Deng](https://doi.org/10.3934/math.20231596) · [Ashrafi–Yousefi](https://ijmsi.ir/files/site1/user_files_529145/admin-A-10-1-25-c62f04d.pdf)

Exact-title, EDV, equiseparability and branch-exchange searches in arXiv,
zbMATH and Crossref, and review of the cited works, found no direct
settlement of the singleton-orbit sufficiency in the searched scope.
Forward citation coverage is incomplete and priority is unverified.
