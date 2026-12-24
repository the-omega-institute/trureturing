---
bibkey: boyerkuenzellylepellico2025wellhued
authors: Geoffrey Boyer, Kirsti Kuenzel, Jeremy Lyle, Ryan Pellico
year: 2025
title: "Well-hued graphs with first difference two"
doi: 10.48550/arXiv.2506.04993
url: https://arxiv.org/abs/2506.04993v1
claim: "Section 3, Conjecture 2 proposes the unrestricted balanced multipartite characterization with independence number alpha(G)."
strata_touched:
  - D5/S3/Combinatorics/Graph/Products/BoyerKuenzelLylePellicoConjectureTwoRefutation
  - D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap
  - D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne
license: citation-only
triage: anchor
---

# The unrestricted well-hued graph conjecture

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2506.04993

Version 1: https://arxiv.org/abs/2506.04993v1

Section 3, Conjecture 2, printed page 10, is the target. The introduction
defines maximal colorability using induced subgraphs and inclusion-maximal
vertex sets, with recoloring allowed. Well-huedness concerns every positive
number of colors.

The conjecture equates connected well-huedness, sequence
`(alpha(G), 2 alpha(G), ..., k alpha(G))`, and chromatic number `k` with
being a spanning subgraph of the balanced complete `k`-partite graph whose
parts have size `alpha(G)`, subject to an induced edgeless-graph exclusion
outside every closed neighborhood. The overline on the forbidden
`K_alpha(G)` is essential: it means an independent set of that order.

Theorem 4 treats independence number two. The paragraph introducing
Conjecture 2 explicitly replaces two by `alpha(G)`; the following paragraph
returns to independence number two. The general conjecture is therefore
distinct from that restricted theorem.

The Lean result refutes the general conjecture using the three by three
rook graph. The known rook-graph classification and maximal-colorability
obstruction belong to Goddard, Kuenzel and Melville (2022), cited in the
companion Library note. No new classification or repaired conjecture is
asserted.

The counterexample used here is the two-coordinate Hamming graph on alphabets of sizes 3 and 3: (i,j) records its two letters, and adjacent vertices differ in exactly one coordinate. Its rows and columns are coordinate-line 3-cliques. Independent sets are partial permutation sets; the three classes of i+j modulo 3 partition all nine vertices into independent transversals of size three. The certified sets S and T admit partitions into two independent color classes and are inclusion-maximal for induced two-colorability: every omitted cell completes a row or column 3-clique, preventing any two-coloring even after recoloring. Their different orders obstruct well-huedness. This is the Hamming partition and maximality use of the source in this note; Conjecture 2 and its refutation retain every finite simple graph and every positive k.

The arXiv version page identifies the article license as CC BY-NC-SA 4.0
(https://creativecommons.org/licenses/by-nc-sa/4.0/). This note is an original
summary for citation; no source code or proof text is copied.

## Prescribed first gap

The final question of Section 5 asks whether every gap $j$ with
$4\leq j\leq a_1-2$ occurs in a connected well-hued graph.
The corona of a clique with pendants realizes the range. For
$a_1=a$, use a clique on $a-j+2$ vertices and $j-2$ base pendants.
[Section 5](https://arxiv.org/html/2506.04993v1#S5.p1.1)

## The intermediate order range

Problem 1 in Section 3 asks for the connected well-hued graphs with
sequence $(2,4,\dots,2k,2k+1,\dots,n(G))$ and $2k+1<n(G)<3k$.
Theorem 6 treats $n(G)\geq3k$ and $k\geq2$ with a clique of order
$n(G)-k$ and the accompanying Hall condition. The Problem 1 dossier
states the characterization and gives the origin of the formal proof.
[Problem 1](https://arxiv.org/html/2506.04993v1#Thmproblem1) ·
[Theorem 6](https://arxiv.org/html/2506.04993v1#Thmtheorem6)
