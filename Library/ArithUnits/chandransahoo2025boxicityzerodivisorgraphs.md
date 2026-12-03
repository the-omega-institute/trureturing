---
bibkey: chandransahoo2025boxicityzerodivisorgraphs
authors: L. Sunil Chandran and Suraj Kumar Sahoo
year: 2025
title: Boxicity of Zero Divisor Graphs
doi: 10.48550/arXiv.2505.12376
url: https://arxiv.org/abs/2505.12376v1
claim: "Question 3.1 asks whether the cubicity of the zero-divisor graph of the integers modulo N is bounded below by Ω(log N) and above by O(a + log N), where a counts the distinct prime factors of N."
strata_touched:
  - D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation
license: citation-only
triage: anchor
---

# Cubicity of zero-divisor graphs

## Verified locator

Definition 1.1 specifies the nonzero zero-divisor graph. Definitions
1.2–1.3 use intersection representations by products of closed real
intervals and define cubicity as the minimum cube dimension. Question
3.1 in §3 asks for the bounds stated above. The formal refutation
addresses the eventual upper bound. [DOI](https://doi.org/10.48550/arXiv.2505.12376) · [Versioned record](https://arxiv.org/abs/2505.12376v1) · [Question 3.1](https://arxiv.org/pdf/2505.12376v1#page=10)

## Multipartite cubicity

F. S. Roberts, *On the boxicity and cubicity of a graph*, in *Recent
Progresses in Combinatorics*, Academic Press, 1969, pp. 301–310, gives the
classical complete multipartite cubicity formula. Its lower bound on the
graph with a parts of size P gives a dimension of at least
a times the ceiling of the base-two logarithm of P. The Lean proof
establishes the sufficient inequality P raised to a at most 2 raised to
the dimension by a direct binary coding argument. The residue embedding
is the step that realizes the multipartite graphs as induced subgraphs in
the setting of Question 3.1. [Chandran–Sahoo reference Rob69](https://arxiv.org/pdf/2505.12376v1#page=11)
