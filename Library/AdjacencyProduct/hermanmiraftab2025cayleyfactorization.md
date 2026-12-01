---
bibkey: hermanmiraftab2025cayleyfactorization
authors: Allen W. Herman and Bobby Miraftab
year: 2025
title: On Matrix Product Factorization of Cayley graphs
doi: 10.48550/arXiv.2512.17110
url: https://arxiv.org/abs/2512.17110v1
claim: The display of Open Problem 6 in arXiv v1 asks for a uniform positive constant guaranteeing injective multiplication of arbitrary subsets of prescribed cardinalities. The opening of Section 2 states a paper-wide symmetry convention.
strata_touched:
  - D5/S3/Arith/Additive/HooshmandProblem214a
license: citation-only
triage: anchor
---

# Herman and Miraftab on Cayley matrix factorization

## Verified locator

Allen W. Herman and Bobby Miraftab, *On Matrix Product Factorization of
Cayley graphs*, arXiv:2512.17110v1, 18 December 2025. The locators below
refer to the preprint. The journal record is *Discrete Applied Mathematics*
**396** (2027), 366–382, DOI 10.1016/j.dam.2026.09.037. The journal
full text was unavailable for verification, so its wording, numbering,
page locators and conventions remain unverified.
[DOI 10.48550/arXiv.2512.17110](https://doi.org/10.48550/arXiv.2512.17110) ·
[arXiv v1](https://arxiv.org/abs/2512.17110v1) ·
[Journal bibliographic record](https://doi.org/10.1016/j.dam.2026.09.037)

- The opening of §2 states that $S,T,U$ are always assumed symmetric
  (inverse-closed). Theorem 2.5 identifies the simple undirected Cayley
  factorization with $U=ST$ and a unique representation of each element
  of $U$, under its hypotheses that $S,T,U$ are symmetric and omit the
  identity. [§2, p. 3](https://arxiv.org/pdf/2512.17110v1#page=3) ·
  [Theorem 2.5, p. 4](https://arxiv.org/pdf/2512.17110v1#page=4)
- Lemma 3.3 formulates the fibre criterion in additive notation for
  nonempty subsets of a finite abelian group.
  [Lemma 3.3, p. 10](https://arxiv.org/pdf/2512.17110v1#page=10)
- Section 5 introduces $S,T\subseteq G$ of sizes $a,b$ and defines
  $N_{S,T}(u)$ as the number of ordered representations $u=st$.
  Problem 6 asks for the largest absolute $c>0$ for which
  $ab\le c\sqrt{|G|}$ guarantees a pair with $N_{S,T}(u)\le1$
  for every $u$, uniformly in finite $G$ and positive integer $a,b$.
  [Problem 6, p. 20](https://arxiv.org/pdf/2512.17110v1#page=20)
- Problem 7 asks separately for an asymptotically sharp threshold with
  the identity excluded from the factors, then invokes symmetry in its
  Cayley-matrix formulation. [Problem 7, p. 21](https://arxiv.org/pdf/2512.17110v1#page=21)

## Packing bound and literature

For a nonempty $A\subseteq G$, a maximal disjoint family of right
translates $A\beta$, indexed by $B\subseteq G$, satisfies
$G=(A^{-1}A)B$ and
$$
|B|\ge\left\lceil |G|/|A^{-1}A|\right\rceil
\ge\left\lceil |G|/(|A|^2-|A|+1)\right\rceil .
$$

- Terence Tao, *Product set estimates for non-commutative groups*, uses
  right translates in the proof of the noncommutative Ruzsa covering
  lemma and obtains the covering by $A^{-1}A$ in this order.
  [Lemma 3.6 and proof, arXiv v3, p. 7](https://arxiv.org/pdf/math/0601431v3#page=7)
- Brad Rodgers and Anurag Sahay, *The VC-dimension of random subsets of
  finite groups*, state a lower bound $N/k^2$ for disjoint left
  translates of a $k$-element set $U$ and derive the stronger
  $N/|UU^{-1}|$ in the proof. Inverting the translates with
  $U=A^{-1}$ gives the right-translate bound.
  [Lemma 5 and proof, arXiv v1, p. 7](https://arxiv.org/pdf/2506.14219v1#page=7)
- M. H. Hooshmand and Mikhail Kabenyuk, *Subindices of two-element
  subsets of finite groups*, give the first ceiling as a lower bound
  for the minimum size of a maximal right subfactor. They cite
  M. H. Hooshmand, *Subindices and subfactors of finite groups*,
  *Communications in Algebra* **51** (2023), 2644–2657. That attribution
  is verified through their §2.1, with the 2023 full text unverified.
  [Hooshmand–Kabenyuk, §2.1, arXiv v1, p. 3](https://arxiv.org/pdf/2610.39463v1#page=3) ·
  [Hooshmand (2023), DOI 10.1080/00927872.2023.2168685](https://doi.org/10.1080/00927872.2023.2168685)
- Mikhail Kabenyuk, *Factors in finite groups and well-covered graphs*,
  identifies maximal right subfactors with maximal independent sets of
  the Cayley graph with connection set $A^{-1}A\setminus\{e\}$.
  The independent domination bound with maximum degree $|A^{-1}A|-1$
  recovers the same estimate.
  [Lemma 2, arXiv v1, p. 2](https://arxiv.org/pdf/2602.06770v1#page=2) ·
  [Equation (12), p. 7](https://arxiv.org/pdf/2602.06770v1#page=7)

The documented search covered the five works returned by the Semantic
Scholar cited-by listing (arXiv:2512.24864, 2607.14848, 2607.27407,
2610.15826 and 2610.34598) and the related packing and subfactor work
identified in the review. It located no earlier statement of either exact
interval in the screened sources. The full texts of Buratti's earlier
fixed-set packing papers were outside the completed review, and an
independent OpenAlex cited-by list was unavailable. Publication priority
remains undetermined.
[Cited-by listing](https://api.semanticscholar.org/graph/v1/paper/17a7aff5a5940059eee02f18d48013c6b30ff354/citations?fields=title,url,externalIds,contexts&limit=20)

For the arbitrary-subset display, the admissible constants are $(0,2)$,
or $(0,4/\sqrt3)$ with both requested sizes bounded by $|G|$.
These intervals combine the packing lower bound, cardinality optimization
and endpoint obstructions. The reading that carries inverse closure over
from §2 and the asymptotic Problem 7 are separate questions.
[Dossier](../../Problems/herman-miraftab-2025-problem-6-arbitrary-subsets.md) ·
[Public proof](https://github.com/the-omega-institute/trureturing/issues/37571#issuecomment-7312416593) ·
[Public settlement](https://github.com/the-omega-institute/trureturing/issues/37571#issuecomment-7312417162)
