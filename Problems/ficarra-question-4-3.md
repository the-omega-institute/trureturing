---
slug: ficarra-question-4-3
bibkey: ficarra2025shellability
doi: 10.37236/12818
url: https://arxiv.org/abs/2312.13006v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Lattices/PureCubicThreeSaturation
---

# Ficarra Question 4.3 — normality and Cohen–Macaulayness

## Problem

For a componentwise discrete polymatroid $P$, are the full multicomplex algebra $K[P]$, the base algebra $K[F(P)]$, and the Rees algebra $\mathcal R(I(P))$ normal? Are they Cohen–Macaulay? These six universal assertions form one numbered source question. The arXiv v2 locator is Question 4.3 in §4, p. 7. The journal locator is Question 12, p. 8, DOI 10.37236/12818. [Versioned question](https://arxiv.org/html/2312.13006v2#S4.ThmTheorem3) · [Journal PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i1p41/pdf#page=8)

## Motivation

The question asks how far Hochster's normal-implies-Cohen–Macaulay theorem and the positive results for ordinary discrete polymatroids extend to mixed facet degrees. The motivation reference is a frozen example of an integrality and saturation argument in a cubic order. The monomial-ring problem has its own carrier and membership tests. [Library note and proofs](../Library/Algebra/ficarra2025shellability.md)

## Gap

Normality fails by an integral missing fraction. Testing Cohen–Macaulayness additionally requires a depth calculation at a prime. In particular, the base algebra of the normality example is a Cohen–Macaulay hypersurface.

## Route

For normality use the downward closure of $\{(0,7),(1,6),(2,2),(3,0)\}$, with a common fraction for the first two algebras and a separate Rees fraction. For depth use the facet tuple $(12,9,5,3,0)$ for the first two and $(12,9,7,3,0)$ for the Rees algebra, indexed by the $x$-exponent starting at zero. A missing fraction whose denominator ideal is the monomial maximal ideal forces depth one in the corresponding localization. For the base algebra this test applies on a boundary subalgebra and then passes to its polynomial extension.

## Falsifier

A failure of a required layer exchange, a fraction identity, the integral equation or the height-one exclusion invalidates the corresponding normality witness. A depth witness additionally requires all generator products entering the denominator ideal and a strict gap between local depth and dimension.

## Evidence

The public issue supplies the normality candidates and a separately timestamped comment supplies the depth candidates. The Library note gives the all-degree layer check, the monic equations, all generator products in the depth argument and the dimension calculation. The registered event covers only the three normality claims here and base-algebra Koszulness from Question 4.4. [Issue #37323](https://github.com/the-omega-institute/trureturing/issues/37323) · [Depth candidates](https://github.com/the-omega-institute/trureturing/issues/37323#issuecomment-7304725402) · [Registered event](https://github.com/the-omega-institute/trureturing/issues/37323#issuecomment-7304860702) · [Proofs](../Library/Algebra/ficarra2025shellability.md)

## Triage

All six universal assertions have counterexamples over every field. The mixed-degree examples are consistent with the cited positive results for ordinary discrete polymatroids. Bandari–Qureshi's earlier $x$-tight ideal independently implies all three negative normality conclusions. The boundary algebra in the depth proof is a previously classified pinched quartic. [Earlier ideal](https://arxiv.org/pdf/2108.00531v1) · [Pinched quartic classification](https://arxiv.org/pdf/2111.05810v2)

## ASSUMED-UNVERIFIED

Historical priority for the explicit answers remains undetermined. The source-level proofs use the interval description and the exact algebras in Ficarra’s paper. The frozen motivation reference concerns a separate example.
