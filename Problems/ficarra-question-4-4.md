---
slug: ficarra-question-4-4
bibkey: ficarra2025shellability
doi: 10.37236/12818
url: https://arxiv.org/abs/2312.13006v2
triage: theorem
motivation_gids:
  - D5/S3/Factorization/HilbertMonoidNonUnique
---

# Ficarra Question 4.4 — Koszulness

## Problem

For a componentwise discrete polymatroid $P$, are the full multicomplex algebra $K[P]$, the base algebra $K[F(P)]$, and the Rees algebra $\mathcal R(I(P))$ Koszul? This is arXiv v2 Question 4.4 in §4, p. 7, and journal Question 13 on p. 8, DOI 10.37236/12818. [Versioned question](https://arxiv.org/html/2312.13006v2#S4.ThmTheorem4) · [Journal PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i1p41/pdf#page=8)

## Motivation

Equal sums of generator exponents produce binomial relations. The frozen motivation reference exhibits distinct factorizations in a separate monoid. Here the degree and minimality of a binomial relation control the quadratic presentation test. The Rees grading also determines the appropriate coefficient module. [Library note and proofs](../Library/Algebra/ficarra2025shellability.md)

## Gap

The full and base algebras are connected standard over $K$ in $t$-degree. For the Rees algebra the paper displays $t$-degree with degree-zero ring $S=K[x_1,\ldots,x_n]$ and leaves the mixed-degree Koszul convention unspecified.

## Route

Use the cubic face at positions $0,1,3$ from the full algebra of the facet tuple $(9,6,2,0)$. For the base algebra of $(7,6,2,0)$, the relation lattice yields a principal quintic. For the Rees algebra of $(x^3,y)$, analyze cotangent spaces at potential standard-graded vertices. For the Rees algebra of $(y^9,xy^6,x^2y^4,x^3)$, retract onto the cubic face to test the monomial tangent cone, the relative Tor diagonal over the Rees grading, and the literal Tor diagonal in positive gradings homogeneous on the monomial generators.

## Falsifier

A degree-two presentation of one of the displayed standard-graded rings would contradict its minimal-relation certificate. For the Rees claims a connected standard grading on the first witness, or a Koszul monomial tangent cone or a diagonal relative Tor on the second, would contradict the corresponding calculation.

## Evidence

The Library note proves the exact presentations, augmentation-preserving face retractions and the necessary Tor statements over every field. The public issue records the base candidate and the separate full and Rees candidates. The registered event includes only the base Koszul clause of this question. [Issue #37323](https://github.com/the-omega-institute/trureturing/issues/37323) · [Full-algebra candidate](https://github.com/the-omega-institute/trureturing/issues/37323#issuecomment-7304725402) · [Rees candidates](https://github.com/the-omega-institute/trureturing/issues/37323#issuecomment-7304789996) · [Registered event](https://github.com/the-omega-institute/trureturing/issues/37323#issuecomment-7304860702) · [Proofs](../Library/Algebra/ficarra2025shellability.md)

## Triage

The full and base assertions each fail over every field in the standard $t$-grading. The mixed-degree Rees clause has the convention-specific negative results above. The earlier ideals of Bandari–Herzog and Bandari–Qureshi already yield the base obstruction. Herzog–Zhu's fiber-cone theorem covers the abstract cubic face. [Bandari–Herzog, Example 3.3](https://arxiv.org/pdf/1206.3069v1) · [Bandari–Qureshi, Example 2.3](https://arxiv.org/pdf/2108.00531v1) · [Herzog–Zhu, Theorem 2.2](https://arxiv.org/pdf/1904.04988)

## ASSUMED-UNVERIFIED

The author's intended mixed-degree Rees convention and historical priority remain undetermined. Other weighted notions of linearity require a specified definition. The restricted questions for ordinary discrete polymatroids are beyond the scope of these mixed-degree witnesses.
