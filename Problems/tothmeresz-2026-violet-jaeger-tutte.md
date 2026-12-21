---
slug: tothmeresz-2026-violet-jaeger-tutte
bibkey: tothmeresz2026hypergraphtutte
doi: 10.37236/13306
url: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result
---

# Tóthmérész Conjecture 55 on violet Jaeger activities

## Problem

The exact short journal quote is

> Embedding activities defined via $<^{\mathrm{violet}\prime}_h$ produce the polynomial $T_H$ for hypergraphs.

The same sentence appears as arXiv v2 Conjecture 5.2. Here $<^{\mathrm{violet}\prime}_h$ orders emerald labels by the first occurrence of an emerald endpoint as an endpoint of the current edge in the tour of the unique violet Jaeger tree representing $h$. [Journal Conjecture 55, page 30](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf#page=30) · [arXiv v2 Conjecture 5.2](https://arxiv.org/html/2310.20639v2#S5.Thmthm2)

Let $H=(V,E)$ be a finite connected hypergraph. Its incidence bipartite graph has violet node set $V$ and emerald node set $E$, with one graph edge for every membership of a violet vertex in an emerald hyperedge. Distinct emerald labels may have identical violet neighborhoods. Fix an arbitrary cyclic ribbon order at every incidence-graph node and a base node-edge pair. The hypertree set $\mathcal H(H)$ consists of all vectors $h(e)=\deg_T(e)-1$ arising from spanning trees $T$ of this graph, with each distinct vector included once. For each hypertree $h\in\mathcal H(H)$, let $T_h$ be the unique violet Jaeger tree representing $h$, meaning that every incidence omitted from $T_h$ is first encountered at its violet endpoint in the based tour.

Order $E$ by the first occurrence, in that based tour, of an emerald endpoint as an endpoint of the current incidence. Write this order as $<^{\mathrm{violet}\prime}_h$. Define $I_h$ by $e\in I_h$ exactly when $h-1_e+1_f$ is not a hypertree for every $f<^{\mathrm{violet}\prime}_h e$. Define $E_h$ by $e\in E_h$ exactly when $h-1_f+1_e$ is not a hypertree for every $f<^{\mathrm{violet}\prime}_h e$. For any single fixed total order on $E$, define the two activity sets by the same transfer rules in that order and sum the same weights over $\mathcal H(H)$ to obtain $T_H(x,y)$. The exact assertion is the identity in $\mathbb Z[x,y]$

$$
T^{\mathrm{violet}\prime}_H(x,y)=
\sum_{h\in\mathcal H(H)}x^{|I_h\setminus E_h|}y^{|E_h\setminus I_h|}(x+y-1)^{|I_h\cap E_h|}=T_H(x,y).
$$

This retains the arbitrary ribbon structure, arbitrary base node-edge pair, every finite connected incidence hypergraph, the unique violet representative and the literal current-edge order. The base can be at a node of either color. The two families use the same hypertree set, with no size, planarity, or embedding-genus restriction.

## Motivation

The journal establishes the emerald partition and nearestness in Theorem 32 and the resulting polynomial equality in Corollary 33, using the general comparison of Theorem 15. The corresponding arXiv v2 results are Theorems 3.6 and 3.3. Bernardi, Kálmán and Postnikov establish the fixed-order partition and nearest-center property in Theorem 9.3 of *Universal Tutte polynomial*, with the polynomial comparison in Theorem 10.6. [Journal, p. 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf#page=17) · [Bernardi–Kálmán–Postnikov, arXiv:2004.00683v2](https://arxiv.org/abs/2004.00683v2)

Kálmán and Tóthmérész, *Hypergraph polynomials and the Bernardi process*, Corollary 6.17, give a unique violet-cut and a unique emerald-cut Jaeger tree for each emerald hypertree of a connected hypergraph with a fixed ribbon structure and base node-edge pair. Their proof uses reversal of the ribbon orders and interchange of the colors. The Lean proof constructs the violet representative by minimizing a finite tour decision word and proves uniqueness using the cut at the first differing decision. [Corollary 6.17, p. 1124](https://doi.org/10.5802/alco.129)

The related frozen theorem `D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result` resolves the distinct decision-tree question. Conjecture 55 compares entire polynomials and demands the actual violet current-edge orders on all hypertrees. [Problem 62 dossier](tothmeresz-2026-hypergraph-embedding-ct-min.md)

## Gap

The paper leaves the violet current-edge polynomial equality open. Its emerald partition applies to a different order assignment. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/46141)

## Route

The proof route uses the violet analogue of the Crapo partition. The interval of a hypertree consists of all integer vectors obtained by decreasing only internally active coordinates and increasing only externally active coordinates.

1. Compare the based tours of spanning trees using the first differing retain/omit decision. Minimize the lexicographic decision word over trees realizing a given hypertree, preferring omission at violet darts and retention at emerald darts. If an omitted incidence is visited emerald-first, a tree-edge exchange at the same emerald endpoint improves the word. The first-difference cut gives uniqueness. The tour segment and cut ordering correspond to Kálmán and Tóthmérész's Lemmas 6.13–6.14. [Primary source](https://doi.org/10.5802/alco.129)
2. For two violet representatives with a common tour prefix, delete the previously omitted incidences and split the first divergent incidence into a singleton part of the graphic matroid. The retaining tree's cut forces that incidence at its prescribed emerald degrees in the remaining graph. The integral partition rank and Rado realization identify the attainable degree-count vectors as polymatroid bases. Symmetric exchange at the singleton gives reciprocal feasible transfers between its emerald label and a different label.
3. Interval membership rules out a unit transfer strictly improving Manhattan distance, since such a transfer would make the later of its two labels passive in a required direction. Symmetric exchange and convexity of absolute-value costs give global nearest-center optimality. Reciprocal transfers at the first differing decision and the shared prefix of label orders force incompatible interval conditions for a common target.
4. To prove coverage, take the finite family of nearest hypertrees to a target. Symmetric exchange precludes nearest hypertrees with a coordinate strictly below and strictly above the same target coordinate. If a nearest hypertree violates an interval permission, a transfer with its earliest feasible earlier partner preserves the minimum distance. The shared tour prefix and the first-difference exchange give a strict lexicographic increase of the signed degree coordinates. The list contains each emerald label once, in order of its first occurrence as an endpoint of the current incidence. A lexicographic maximum therefore supplies a containing interval.
5. Hypertree coordinate totals are all $|V|-1$. At any target, equal Manhattan distances to two centers of the same total force equal increasing and decreasing distances separately. The common weighted lattice series factors over each partition. For $0\le u,v<1$, substitute $X=(1-v)^{-1}$ and $Y=(1-u)^{-1}$. The factors for neither, internal only, external only, and both activities are $1$, $X$, $Y$, and $X+Y-1$. Equality for every $X,Y>1$ yields equality of real polynomials and then of integer polynomials by injectivity of the coefficient map. Apply this comparison to the violet and fixed-order partitions.

## Falsifier

A finite connected based ribbon incidence structure with a fully enumerated set of hypertrees, unique violet representatives and an exact coefficient discrepancy between the violet and fixed-order polynomials would refute the assertion.

## Evidence

Lean verifies `D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals.violetActivityPolynomial_eq_fixedOrder` with axioms `propext`, `Classical.choice` and `Quot.sound`. It quantifies over finite ribbon incidence graphs with injective violet–emerald endpoint pairs, connected full incidence graph, any base dart and any fixed emerald label order. The conclusion is the full equality in `MvPolynomial Bool ℤ`, where `false` is the internal variable and `true` is the external variable. Equal neighborhoods of distinct emerald labels still give distinct incidence pairs. [Lean declaration](../D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.lean) · [Canonical Scribe](../Blueprint/D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.scribe.cs)

The single validated Reg registration covers `VioletJaegerTour.Ribbon.sum_emeraldDegree`. Registration of the remaining named statements is an open audit. [Reg audit](https://github.com/the-omega-institute/trureturing/issues/46141#issuecomment-7900459758)

## Triage

Tier 1 external named conjecture with a Lean-verified proof of the exact journal Conjecture 55 and arXiv v2 Conjecture 5.2. The canonical Scribe binds the proved resolution to `violetActivityPolynomial_eq_fixedOrder`. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/46141) · [Journal Conjecture 55](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf#page=30) · [arXiv v2 Conjecture 5.2](https://arxiv.org/html/2310.20639v2#S5.Thmthm2)

The violet and fixed orders each partition the integer lattice into nearest-center activity intervals on the same constant-total hypertrees. The weighted lattice-series comparison `Activities.polynomial_eq` identifies their two-variable polynomials. [Series comparison](../D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.lean)

## ASSUMED-UNVERIFIED

Publication priority and exhaustive literature coverage remain unverified. The bounded search found zero journal-DOI citations in Crossref and the direct OpenAlex lookup, zero indexed results for the arXiv API query for “violet Jaeger” and “embedding activities,” and no duplicate in the repository search. The broader OpenAlex keyword query returned HTTP 429. [Literature search scope](https://github.com/the-omega-institute/trureturing/issues/46141) · [OpenAlex record](https://openalex.org/W7221031288)
