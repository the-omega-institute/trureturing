---
slug: oboudi-2013-starlike-tree-totality
bibkey: oboudi2013starlikeorder
doi: 10.48550/arXiv.1303.3222
url: https://arxiv.org/abs/1303.3222v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation.result
---

# Oboudi's fixed-order, fixed-degree starlike-tree totality guess

## Problem

Mohammad Reza Oboudi states the guess immediately before Conjecture 3 in §6, printed p. 13.

> Let $T_{n,k}=\{T(n_1,\ldots,n_k):n_1\geq\cdots\geq n_k\geq 2\ \text{and}\ \sum_{i=1}^k n_i=n\}$. We guess that $(T_{n,k},\succeq)$ is a totaly ordered set.

The guess requires $G\succeq H$ or $H\succeq G$ for every pair in every fixed-order, fixed-maximum-degree family. Section 3 defines $G\succeq H$ by $I(G,x)\leq I(H,x)$ throughout $[\xi(G),0]$, where $\xi(G)$ is the greatest real root of $I(G,x)$. Section 4 gives the tree $T(a_1,\ldots,a_k)$ a degree-$k$ center whose deletion leaves paths of orders $a_i-1$. The family display indexes by tuple sum. Lean indexes by vertex order, which is the tuple sum minus $k$ plus one. For fixed $k$, the two indices give the same families. The corrected claim uses one labeling for each graph, requires the center to be adjacent exactly to the vertex with path position zero on every path, and requires the path adjacency relation. [Oboudi, arXiv:1303.3222v1, §§3, 4 and 6](https://arxiv.org/pdf/1303.3222v1)

## Motivation

Theorem 14 gives weak comparability when one arm tuple majorizes the other. Conjecture 3 separately proposes a strict lexicographic rule. The existing ten-vertex refutation of that rule uses a comparable pair. [Conjecture 3 dossier](oboudi-2013-starlike-tree-order.md) · [PR #38700](https://github.com/the-omega-institute/trureturing/pull/38700)

## Gap

Totality would also compare pairs with crossing prefix sums. Beaton and Cameron give an incomparable pair of eight-vertex trees, one with two branching vertices. The antichain preprint constructs families using decorated paths, and its published width results for all 14-vertex trees do not identify an incomparable fixed-degree starlike pair. A bounded search of the displayed references, seven zbMATH citing records, nine distinct OpenAlex citing records across the two Oboudi versions, and targeted starlike searches found no explicit prior settlement of this precise claim. [Beaton–Cameron, §3.1 and Figure 16](https://doi.org/10.30538/psrp-odam2022.0077) · [Antichain preprint, §§4 and 9](https://doi.org/10.5281/zenodo.24730850) · [zbMATH citations](https://zbmath.org/?q=rf%3A6890319) · [OpenAlex citations](https://api.openalex.org/works?filter=cites:W2794213857%7CW1491407270) · [Preregistration #41155](https://github.com/the-omega-institute/trureturing/issues/41155)

## Route

Take $A=T(8,3,3,3)$ and $B=T(5,5,5,2)$. The center-deleted path orders are $(7,2,2,2)$ and $(4,4,4,1)$. Both trees have order $14$ and maximum degree $4$. Let $P_A=I(A,x)$ and $P_B=I(B,x)$. Splitting on center membership gives the ascending coefficient lists

| Polynomial | Coefficients |
| --- | --- |
| $P_A$ | $1,14,78,223,350,294,114,12$ |
| $P_B$ | $1,14,78,223,352,309,144,28$ |

At $x=-1/4$ the values are $-9/4096$ and $-11/4096$. For both polynomials all coefficients of $9^7P((t-2)/9)$ are positive. Thus both polynomials are positive for $x\geq-2/9$. Continuity and finiteness of their real root sets put both greatest real roots in $(-1/4,-2/9)$.

## Falsifier

The identity $P_B-P_A=x^4(2x+1)(8x^2+11x+2)$ gives $-320/4782969$ at $-2/9$ and $9/78125$ at $-1/5$. Both test points lie in both comparison intervals. The first refutes $A\succeq B$ and the second refutes $B\succeq A$.

## Evidence

The proof of `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation.result` checks the tree and arm premises, the center split, the individual arm counts, both greatest roots and both comparisons. Lean checked the proof of the literal negation with axiom closure `propext`, `Classical.choice` and `Quot.sound`. Independent exact subset enumeration and the path recurrence $F_0=1$, $F_1=1+x$, $F_m=F_{m-1}+xF_{m-2}$ agree on both coefficient lists. [Preregistration #41155](https://github.com/the-omega-institute/trureturing/issues/41155)

The frozen module `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation` supplies `ArmVertex`, `HasArms` and `independencePolynomial`. The corrected local predicate adds the endpoint condition while retaining the same path adjacency relation. The interval clause of its `GraphGreater` specifies the weak comparison used here. Its module statement ID is `sha256:27310185c5337cec66e54b2199cf8469aff963c3181661ff1099fb045ccaf093`. [Frozen record](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation.lean.json)

The center-split and disjoint-union proof adapts private counting arguments in `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree`, with module statement ID `sha256:cbddccd4371eb09c4001ee84fe255b7746441db347fa4567eca10b00d0508287`. [Frozen record](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.lean.json)

## Triage

### What the settlement shows

**Proved.** The prefix sums $(8,11,14,17)$ and $(5,10,15,17)$ cross. The polynomial difference changes sign inside both comparison intervals, so weak comparability fails even on independence-equivalence classes. Theorem 14 still gives comparability for majorization-comparable tuples. [Oboudi, Theorem 14](https://arxiv.org/pdf/1303.3222v1#page=13)

## ASSUMED-UNVERIFIED

The publisher and zbMATH identify Oboudi's 2018 article in *Ars Combinatoria* 137, pp. 149–164. Its full text and its treatment of the fixed-degree starlike totality guess remain unverified. The refutation is attributed to the question as stated in arXiv:1303.3222v1. Publication priority remains unverified. [Publisher contents](https://combinatorialpress.com/ars/vol137/) · [zbMATH Zbl 1474.05208](https://zbmath.org/6890319)
