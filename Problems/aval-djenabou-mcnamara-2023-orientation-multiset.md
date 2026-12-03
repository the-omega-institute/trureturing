---
slug: aval-djenabou-mcnamara-2023-orientation-multiset
bibkey: avaldjenaboumcnamara2023quasisymmetric
doi: 10.5802/alco.273
url: https://alco.centre-mersenne.org/articles/10.5802/alco.273/
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset.result
---

# Orientation multisets of finite trees

## Problem

Question 5.5 in §5.4 of *Quasisymmetric functions distinguishing trees* asks the following. Typesetting is normalized. [Journal article](https://doi.org/10.5802/alco.273)

> Given an undirected tree $G$, construct the multiset $\{X_{\vec G}(\mathbf{x},t)\}_{\vec G}$ as $\vec G$ varies over all orientations of $G$. Do the same for a different undirected tree $H$. Are the multisets for $G$ and $H$ always different?

Here different means nonisomorphic. Taking the contrapositive gives the formal conclusion that equality of the two multisets implies graph isomorphism. Lean quantifies over finite vertex types in two independent universes and assumes both undirected simple graphs are trees. Each coefficient records the count of proper colorings with the given ascent degree and finitely supported color exponent. Each actual orientation contributes one copy of that whole coefficient function. Index zero denotes the paper’s first color.

## Motivation

The question asks how much information is retained by keeping the chromatic quasisymmetric functions of all edge orientations together with their multiplicities.

## Gap

Hasebe–Tsujie proved completeness for the strict order quasisymmetric function of a rooted tree. Loehr–Warrington extracted the top ascent coefficient for two already outward orientations. Equality of orientation multisets only supplies a matching orientation. It remains to detect outwardness from its coefficients before applying rooted reconstruction. [Hasebe–Tsujie](https://doi.org/10.1007/s10801-017-0761-7) · [Loehr–Warrington](https://arxiv.org/abs/2206.05392v3)

## Route

Choose a root and orient the first tree away from it. The multiset equality provides a matching orientation on the second tree. A matching pair has equal vertex counts and equal edge counts. At the top ascent degree the coefficient counts strictly increasing colorings. The greatest first-color exponent counts the sources and forces the matching orientation to have a unique source. In a tree every vertex is reachable from that source, so the second orientation is outward. The two strict rooted coefficient tables are equal.

The strict-color polynomial separates the least color at the root and produces the child product. Comparing the resulting linear factors gives matching child slopes with multiplicity. Ratio propagation followed by evaluation and cancellation gives proportional polynomials at the smaller palettes. Induction glues the child order isomorphisms, and order covers recover the original graph edges.

## Falsifier

A counterexample would be a pair of finite nonisomorphic undirected trees whose full monomial coefficient functions agree as multisets over their actual orientations. The compiled implication rules out such a pair.

## Evidence

- Definition 2.1 and Question 5.5 in the journal article fix the coefficient model and quantifiers. [Primary text](https://doi.org/10.5802/alco.273)
- The question and settlement criterion are stated in [issue #38701](https://github.com/the-omega-institute/trureturing/issues/38701).
- `AvalOrientationMultiset.paperMultiset_eq_iff` equates the full coefficient multiset comparison with the finite-palette comparison. `AvalOrientationMultiset.result` gives the resulting isomorphism.

## Triage

**Proved.** Question 5.5 has an affirmative answer. The argument already needs only an occurrence in the second tree’s collection of the function from one outward orientation of the first tree. The general finite-alphabet proof gives the sufficient bounds $L(0)=0$, $L(1)=2$ and $L(N)=L(N-1)+N+2$ for $N\ge 2$.

**Literature-attested.** Hasebe–Tsujie Theorem 1.3 establishes rooted completeness, and Zhou gives reconstruction from finite quasisymmetric data. Colmenarejo–Klein Theorem 3.13 concerns the sum over orientations. [Hasebe–Tsujie](https://doi.org/10.1007/s10801-017-0761-7) · [Zhou](https://arxiv.org/abs/2008.00424v2) · [Colmenarejo–Klein](https://arxiv.org/abs/2601.23170v2)

**Open here.** Optimal uniform palette length and the paper’s separate Conjecture 1.2 on individual directed-tree strict order enumerators remain outside the conclusion.

## ASSUMED-UNVERIFIED

Priority for the exact multiset result remains undetermined beyond the sources cited here.
