---
bibkey: alsinai2026detour
authors: Ammar Alsinai and Hanan Ahmed
year: 2026
title: Detour different-distance sets in graphs
doi: 10.48550/arXiv.2611.26653
url: https://arxiv.org/abs/2611.26653v1
claim: "Problem 4.3 asks for the lower detour different-distance number of lollipops and both numbers for sunlets. Theorem 2.8 specifies the lollipop family and gives its upper number."
strata_touched:
  - D5/S3/Combinatorics/Graph/Lollipop/DetourDistance
  - D5/S3/Combinatorics/Graph/Sunlet/DetourPath
license: citation-only
triage: anchor
---

# Alsinai and Ahmed, Detour different-distance sets in graphs

Section 1 defines detour distance as the edge length of a longest simple path
and sets the diagonal to zero. Definition 1.1 takes the minimum and maximum
cardinalities of inclusion-maximal nonempty proper sets whose vertices have
distinct detour distances from every outside vertex.

Section 2.5, Theorem 2.8, defines the lollipop $L(m,n)$ using a clique
$K_m$ with $m\ge 3$ and an attached path of $n\ge 1$ edges. It gives the
upper detour different-distance number $n+1$. The formalization of the
lower number writes $d=m-1$ for the number of nonattachment clique vertices.

Section 2.8 defines the corona. Theorem 2.14(i) applies to the triangle sunlet
because both the triangle and the two-vertex complete graph meet its
Hamiltonian-connectedness hypotheses. The proof of Theorem 2.1 gives the
longer-arc formula for distinct cycle vertices. The block sum of Lemma 3.3
adds one edge for each leaf endpoint at distinct indices and gives distance
one across the single-edge block of a core–leaf pair. Lemma 3.4 establishes
that each such pair is a DDD set.

Problem 4.3 (page 13) asks:

> Determine ddD for lollipops, barbells and tadpoles, and both numbers for grids, sunlets, snakes and generalized Petersen graphs.

## Verified locator

- DOI 10.48550/arXiv.2611.26653
- Versioned record https://arxiv.org/abs/2611.26653v1
- Section 1 and Definition 1.1, proof of Theorem 2.1, Section 2.5 and Theorem 2.8 (page 6), Section 2.8 and Theorem 2.14(i), Lemmas 3.3–3.4, and Section 4 Problem 4.3 (page 13). https://arxiv.org/pdf/2611.26653v1
