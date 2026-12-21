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

The journal proves the emerald embedding identity in Theorem 32 and Corollary 33 (arXiv v2 Theorems 3.6 and 3.3), using the general comparison of Theorem 15. Bernardi, Kálmán and Postnikov establish the fixed-order interval partition and nearest-center property in Theorem 9.3 of *On the Tutte polynomial of a hypergraph*, with the polynomial comparison in Theorem 10.6. [Journal, p. 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf#page=17) · [Bernardi–Kálmán–Postnikov, arXiv:2004.00683v2](https://arxiv.org/abs/2004.00683v2)

The related frozen theorem `D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result` resolves the distinct decision-tree question. Conjecture 55 compares entire polynomials and demands the actual violet current-edge orders on all hypertrees. [Problem 62 dossier](tothmeresz-2026-hypergraph-embedding-ct-min.md)

## Gap

The paper poses the violet current-edge equality even though its emerald identity and the fixed-order identity hold. The preregistration in issue #46141 records the exact question and bounded literature search. The journal and arXiv v2 both state the conjecture. Crossref and the direct OpenAlex lookup recorded zero journal-DOI citations, the arXiv API query for “violet Jaeger” and “embedding activities” returned zero indexed results, and the broader OpenAlex keyword query returned HTTP 429. The recorded repository search found no duplicate. [Preregistration and literature check](https://github.com/the-omega-institute/trureturing/issues/46141) · [OpenAlex record](https://openalex.org/W7221031288)

## Route

The proof route uses the violet analogue of the Crapo partition. The interval of a hypertree consists of all integer vectors obtained by decreasing only internally active coordinates and increasing only externally active coordinates.

1. Compare the based tours of spanning trees using the first differing retain/omit decision. A lexicographically extremal decision word among trees realizing a given hypertree gives a violet representative: an omitted incidence visited emerald-first admits a tree-edge exchange at the same emerald endpoint which improves the word. The first-difference cut gives uniqueness. These tour-cut arguments use the segment property of Kálmán and Tóthmérész, *Hypergraph polynomials and the Bernardi process*, Lemmas 6.13–6.14. [Primary source](https://doi.org/10.5802/alco.129)
2. For two violet representatives with a common tour prefix, delete the previously omitted incidences and split the first divergent incidence into a singleton part of the graphic matroid. The retaining tree's cut forces that incidence at its prescribed emerald degrees in the remaining graph. The integral partition rank and Rado realization identify the attainable degree-count vectors as polymatroid bases. Symmetric exchange at the singleton gives reciprocal feasible transfers between its emerald label and a different label. [First-difference exchange and forced cut](https://github.com/the-omega-institute/trureturing/issues/46141#issuecomment-7899036869)
3. Interval membership rules out a unit transfer strictly improving Manhattan distance, since such a transfer would make the later of its two labels passive in a required direction. Symmetric exchange and convexity of absolute-value costs give global nearest-center optimality. Two intervals containing the same target must agree on the common initial sequence of labels, by fixing earlier coordinates and varying the next target coordinate to both extremes. The first divergent decision then produces reciprocal transfers with a label outside the common prefix, forcing incompatible inequalities for that target coordinate. [Partition argument](https://github.com/the-omega-institute/trureturing/issues/46141#issuecomment-7898636433)
4. To prove coverage, take the finite family of nearest hypertrees to a target. Symmetric exchange ensures a uniform sign of each coordinate relative to the target throughout this family. If a hypertree violates an interval permission, transfer between the offending coordinate and its earliest feasible earlier partner. The transfer preserves the minimum distance. That partner must occur in the common prefix of the original and new tour, since the first-difference exchange would otherwise supply an earlier partner. The signed list of degree coordinates read at all current incidences of the tour strictly increases lexicographically. A maximum of these lists has no offending coordinate, so its interval contains the target. [Lexicographic coverage](https://github.com/the-omega-institute/trureturing/issues/46141#issuecomment-7898848284)
5. Hypertree coordinate totals are all $|V|-1$. At any target, equal Manhattan distances to two centers of the same total force equal increasing and decreasing distances separately. The common weighted lattice series factors over each partition. For $0\le u,v<1$, substitute $X=(1-v)^{-1}$ and $Y=(1-u)^{-1}$. The factors for neither, internal only, external only, and both activities are $1$, $X$, $Y$, and $X+Y-1$. Equality for every $X,Y>1$ yields equality of real polynomials and then of integer polynomials by injectivity of the coefficient map. Apply this comparison to the violet and fixed-order partitions.

## Falsifier

A finite connected based ribbon incidence structure with a fully enumerated set of hypertrees, unique violet representatives and an exact coefficient discrepancy between the violet and fixed-order polynomials would refute the assertion.

## Evidence

The series module [TothmereszActivitySeries.lean](../D5/S3/Combinatorics/TothmereszActivitySeries.lean) establishes the algebraic comparison in `Activities.polynomial_eq`. It takes a finite common family of integer coordinate vectors, equal coordinate totals, a unique containing center for each lattice point in each of two activity families, and Manhattan-nearestness of each such center. The conclusion is equality in `MvPolynomial Bool ℤ` with `false` the internal and `true` the external variable. This is the available compiled ingredient for step 5. The exact graph-and-tour declaration and verified instantiation of these hypotheses are pending in the conjecture proof delivery.

The issue reports coefficient agreement on Figure 7 and on the five-hyperedge Problem 62 input, on 1,573,194 based cases with at most seven incidence-graph vertices, and on a separate 10,584 based cases of size $(3+3)$. Figure 7 at $(X,Y)=(2,3)$ gives 464 for the fixed and violet current-edge orders and 336 for the violet first-current-node control. These are reported finite checks. [Finite verification](https://github.com/the-omega-institute/trureturing/issues/46141#issuecomment-7895262161)

## Triage

Tier 1 external named conjecture, preregistered in [issue #46141](https://github.com/the-omega-institute/trureturing/issues/46141). The exact scope includes arbitrary connected finite incidence structures with distinct hyperedge labels and bases at either color. It concerns the full integer polynomial, including every coefficient and both variables. The size-at-most-two and cut-vertex reductions reported in the issue are special-case and structural results. [Graph case](https://github.com/the-omega-institute/trureturing/issues/46141#issuecomment-7898274695) · [Block reduction](https://github.com/the-omega-institute/trureturing/issues/46141#issuecomment-7898449874)

## ASSUMED-UNVERIFIED

The universal violet-current-edge identity, the graph-and-tour Lean bridge, and the final declaration's kernel and axiom report remain unverified in this tree. The exact resolution declaration, its compiled statement and axiom closure, and the Scribe resolution binding remain pending. Publication priority and exhaustive worldwide literature coverage remain unverified.
