---
slug: rikhsiboev-2026-problem-7-3-dendriform-classification
bibkey: rikhsiboev2026dendriformsurvey
doi: 10.48550/arxiv.2611.19249
url: https://arxiv.org/abs/2611.19249v2
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Algebra/DendriformClassificationRefutation.result
---

# Rikhsiboev Problem 7.3 on two-dimensional dendriform classifications

## Problem

In *Classification problems for diassociative and dendriform algebras: a survey*, arXiv:2611.19249v2, §7, printed p. 10, Ikrom M. Rikhsiboev asks

> Check the classifications of two-dimensional dendriform algebras over fields of characteristic 2 and 3 [72] in the light of Remark 5.2, for example by computer algebra.

Reference [72] is I. S. Rakhimov and U. Bekbaev, *Two-dimensional Dendriform Algebra Structures over Any Base Field*, *Malaysian Journal of Mathematical Sciences* 19(3), 891–920 (2025), DOI 10.47836/mjms.19.3.07, Library key `rakhimovbekbaev2025dendriform`. Definition 2.1 is on pp. 893–894, Theorem 3.3 on pp. 916–917 and Theorem 3.4 on pp. 917–918.
[Versioned question](https://arxiv.org/pdf/2611.19249v2#page=10) · [Survey source note](../Library/Certificates/rikhsiboev2026dendriformsurvey.md) · [Journal PDF](https://mjms.upm.edu.my/fullpaper/2025-September-19-3/Rakhimov%2C%20I.%20S.-891-920.pdf) · [Journal source note](../Library/Certificates/rakhimovbekbaev2025dendriform.md) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/35891)

## Motivation

The printed theorems present their entries as representative dendriform algebras over an arbitrary field of the indicated characteristic. Completeness requires every pair of nonzero bilinear products satisfying the three identities to be isomorphic to an entry at an allowed parameter. Validity requires the products of each listed entry at every allowed parameter to satisfy the identities.

## Gap

The claims fail in two different ways. In characteristic 2 a valid algebra has no representative in the printed table. In characteristic 3 an allowed table entry fails the first dendriform identity.

## Route

A choice of basis identifies every two-dimensional vector space over a field $F$ with $F^2$. Matrices $A$ and $B$ encode the left and right bilinear products in columns $11,12,21,22$. The Lean module transcribes both 15-label tables. In characteristic 2, label 1 has $\delta_1\ne 0$, label 2 has $\gamma_4\ne 0$, and label 10 has $\delta_4\in\{0,1\}$. In characteristic 3, label 1 has $\delta_1\ne 0$ and label 5 has $\delta_4\in\{0,1\}$. All parameters lie in $F$. Every other label is unparameterized. A linear isomorphism must preserve both products in their printed order.

## Falsifier

For characteristic 2 use $P((a,b),(c,d))=(ac,ac-ad+bd)$ and $Q((a,b),(c,d))=(0,-ac+ad)$. These are the integral structure constants of the complex-list model Dend₂⁸. Both products are nonzero, and expanding the three identities verifies them. If $P(v,v)=0$ then the first coordinate forces $a=0$ and the second forces $b=0$. Label 2 has a zero first column in $A$. Every other label has a zero fourth column in $A$. Each therefore has a nonzero basis vector with left square zero. Its inverse image under an isomorphism would contradict the model's diagonal property.

For characteristic 3 use label 5 at $\delta_4=1$. At $(e_1,e_2,e_2)$ the two sides of the first identity are $0$ and $2e_2$. The vector $2e_2$ is nonzero in characteristic 3.

## Evidence

The public Lean definition `claim : Prop` is a disjunction over fields with carriers in `Type 0`. Its first disjunct asserts that some field of characteristic 2 has a complete table in Theorem 3.3. Its second asserts that some field of characteristic 3 has a valid table in Theorem 3.4. The public theorem `result : ¬ claim` refutes both disjuncts. The private proof `two_incomplete` shows the characteristic-2 table is incomplete over any field in any carrier universe. The private proof `three_unsound` shows the characteristic-3 table is invalid over any field of characteristic 3 in any carrier universe.
[Lean module](../D5/S0/Certificates/Algebra/DendriformClassificationRefutation.lean) · [Blueprint](../Blueprint/D5/S0/Certificates/Algebra/DendriformClassificationRefutation.md)

## Triage

- **Proved.** Theorem 3.3 omits an isomorphism class for every field of characteristic 2. The obstruction is invariant under linear isomorphisms preserving the left product.
- **Proved.** Theorem 3.4 includes an invalid allowed row over every field of characteristic 3. A failure at one basis triple suffices to refute its validity.
- **Open.** Corrected exhaustive classifications, including pairwise isomorphism and parameter identifications, remain open here. The characteristic-3 argument settles validity of the list. Completeness and uniqueness of its valid entries remain unchecked.

## ASSUMED-UNVERIFIED

The preregistration records the scope of the literature search. The two citing works counted by OpenAlex and the full text of the 2010 complex classification remain unchecked.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35891)
