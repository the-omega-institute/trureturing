---
bibkey: gaoli2020sandpileidentity
authors: Yibo Gao, Rupert Li
year: 2021
title: "Compatible recurrent identities of the sandpile group and maximal stable configurations"
doi: 10.1016/j.dam.2020.08.028
url: https://arxiv.org/abs/2008.10079v1
claim: "The paper studies graphs whose recurrent identities for different sinks are compatible and graphs whose maximal stable configuration is the recurrent identity, proves this complete maximal identity property for several families including K_4 □ P_2, and conjectures, after computations for 1 < i, j <= 50, that K_4 □ P_2 is the only Cartesian product K_i □ P_j with the property. Conjecture 6.2 classifies strong path products with 2 ≤ i ≤ j by i = 2 and j = 2 or j ≡ 1 modulo 3."
strata_touched:
  - D5/S3/StatisticalMechanics/SandpileCompleteMaximalIdentity
  - D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge
  - D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion
license: citation-only
triage: anchor
---

# Gao and Li, compatible recurrent identities of the sandpile group

## Verified locator

DOI: https://doi.org/10.1016/j.dam.2020.08.028 (Discrete Appl. Math. 288, 123–137, 2021).

Source: https://arxiv.org/abs/2008.10079v1

Y. Gao and R. Li, arXiv:2008.10079v1. Quotations are from the v1 TeX source (`Paper/Conjectures.tex`).

## Statement

In the abelian sandpile model on a graph $G$ with sink $s$, the maximal stable configuration $m_G$ has $\deg v-1$ chips at every vertex $v$. $G$ has the maximal identity property at $s$ if $m_G$ is the recurrent identity for the sink $s$, and the complete maximal identity property if this holds for every vertex. After computations for $1<i,j\le50$ the source states:

> For $i,j \in \mathbb{Z}_{>1}$, the only graph $K_i \cp P_j$ which has the complete maximal identity property is $K_4 \cp P_2$.

with $\cp$ the Cartesian product, and proves the cases $j=2$ and $j=3$.

Conjecture 6.2 of the same version concerns the strong product $P_i\boxtimes P_j$ for integers $2\le i\le j$. Its complete maximal identity property is equivalent to $i=2$ and either $j=2$ or $j\equiv1\pmod3$. Proposition 6.1 establishes the width-two classification. [Conjecture 6.2](https://arxiv.org/html/2008.10079v1#S6.Thmtheorem2).

## Encoding and boundary

The Cartesian companion candidate states the property at a sink as membership of $m_G$ in the image of the integer reduced Laplacian (the maximal stable configuration is recurrent, and each class contains exactly one recurrent configuration), and contains a proof term asserting for all $i,j\ge2$ that every sink of $K_i\square P_j$ has the property exactly when $(i,j)=(4,2)$: a difference of firing values across two clique coordinates satisfies a tridiagonal system along the path whose corner cofactor is $1$, so integrality forces a continuant to divide $ij-2$. The checked Lean theorem `GaoLiStrongPath.gao_li_conjecture62` proves the strong-product classification using the same integer-image criterion. Its graph has pairs of path vertices, with two distinct pairs adjacent when both coordinate differences have absolute value at most one. The complete property requires image membership for every sink, and the reduced matrix retains the degrees of the original graph. This interpretation relies on the source recurrence theory.

Current-base compilation and admission of the Cartesian clique–path candidate remain unverified. The bounded literature search reported in [#26439](https://github.com/the-omega-institute/trureturing/issues/26439) does not establish exhaustive novelty, priority, or the absence of other versions or later solutions. The recurrent-identity interpretation uses the source literature and is not a Lean theorem of this module.
