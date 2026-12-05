---
slug: benjamini-kozma-tzalik-2026-power-of-two-tile-count
bibkey: benjaminikozmatzalik2026tiles
doi: 10.37236/14513
url: https://arxiv.org/abs/2303.07956v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/IntegerTilings/ExactCutoffCount.exact_cutoff_count
---

# Benjamini–Kozma–Tzalik Question 9 counts at each cutoff

## Problem

In *The Number of Tiles of ℤᵈ*, Question 9 on page 6 begins with the
counting clause “How many tiles are contained in the set
{1, 2, 4, …, 2ⁿ}?” For each natural number $n$, let $T(n)$ count nonempty
subsets $S$ of $\{2^i : 0\le i\le n\}$ whose translates by some subset of
$\mathbb{Z}$ partition $\mathbb{Z}$. Each tile is counted once even if it
has multiple translation sets. The question's second clause asks whether
all such sets have size one or two. Its resolution is given by the
separate `PowerOfTwoTile.result`. [Question 9, page 6](https://arxiv.org/pdf/2303.07956v2#page=6)

## Motivation

The sets of possible cardinalities across all cutoffs and the
existence of a tile of size three leave the count at an individual
cutoff undetermined. The valuation-pattern formulation asks for a
finite count for every $n$ with a single criterion for all prime supports.
[Preregistration #39599](https://github.com/the-omega-institute/trureturing/issues/39599#issuecomment-7403818609)

## Gap

The preregistration records a bounded literature screen. The checked
sources include Coven and Meyerowitz's cyclotomic tiling criteria and
the follow-up on boxes. The screen found no count for this ambient set
at every cutoff. The proof uses periodicity and a divisor-exclusion
graph criterion across all prime supports.
[Preregistration and source screen](https://github.com/the-omega-institute/trureturing/issues/39599)

## Route

Write $V_n=\{0,\ldots,n\}$. For every odd $k\ge 3$, give an unordered
pair of distinct exponents $i,j$ the vector label
$\ell_k(i,j)=(v_p(2^{|i-j|}-1))_{p\mid k,\ p\ \mathrm{prime}}$.
Let $L_{k,n}$ be the set of label vectors for gaps $1$ through $n$.
For each nonempty $F\subseteq L_{k,n}$ and each prime $p\mid k$, let
$D_p(F)=\{f_p:f\in F\}$. Rank the depths in each coordinate starting
at zero. The vertices of $G_{k,F}$ are tuples of words of length
$|D_p(F)|$ over the $p$-letter alphabet in each coordinate. Two distinct
vertices are adjacent when their common-prefix lengths form the vector
of coordinate ranks of some $f\in F$. The accepted signatures comprise
the finite set
$$
\mathcal{A}_{k,n}
=
\left\{F\subseteq L_{k,n}: F\ne\varnothing,k\,\alpha(G_{k,F})=\prod_{p\mid k,\ p\ \mathrm{prime}} p^{|D_p(F)|}\right\},
$$
where $\alpha$ is the independence number. Periodicity, prime-support
reduction and divisor exclusion identify the tiling test with the
independence-number equality. Deleting unused depths scales the
independence number and the graph order by the same alphabet size.

For $U\subseteq F$, let $H_{k,n,U}$ be the graph on $V_n$ whose edges
are the distinct pairs with label in $U$. If $c_k(H)$ counts
unordered $k$-vertex cliques, the multiplicity of $F$ is
$$
M_{k,n}(F)=\sum_{U\subseteq F}(-1)^{|F|-|U|}\,c_k(H_{k,n,U}).
$$
A $k$-subset with signature $S_0$ is a clique precisely for $U$
containing $S_0$. The alternating sum over those $U$ is one when
$S_0=F$ and zero otherwise. Thus the total is
$$
T(n)=(n+1)+\binom{n+1}{2}
+\sum_{\substack{3\le k\le n+1\\ k\ \mathrm{odd}}}
\ \sum_{F\in\mathcal{A}_{k,n}} M_{k,n}(F)
\qquad(n\ge 0).
$$
The first two terms count the singletons and pairs. Larger even
cardinalities are excluded. The sums use finite graphs and do not
require a search over candidate tiling periods or translation sets.

## Falsifier

A cutoff at which an independently determined count of these subsets
differs from the displayed integer sum would falsify the formula.
A tiling subset of an odd size at least three whose realized signature
fails the graph test, or a subset with an accepted signature that fails
to tile, would falsify the criterion used in the count.

## Evidence

`BKT.exact_cutoff_count` counts the filtered powerset of
`powers (range (n + 1))` by its cardinality cast to `Int`.
The filter is `S.Nonempty ∧ Tiles S`. Its outer index `oddSizes n`
selects the odd integers from $3$ to $n+1$ inclusive, and the inner
index selects the nonempty accepted subsets of the positive-gap
label image. The two small-cardinality terms are also cast to
`Int`, as required by the signed clique sum. The axiom closure
is `Classical.choice`, `Quot.sound` and `propext`.

- [Exact cutoff count](../Blueprint/D5/S3/Combinatorics/IntegerTilings/ExactCutoffCount.md)
- [Tiling predicate and second clause](../Blueprint/D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.md)

## Triage

The exact count and the signature-fiber formula are proved for all
natural cutoffs. The same graph test decides tileability for every
odd-cardinality subset of powers of two of size at least three. The
formula gives $T(0)=1$ and $T(1)=3$ because the outer sums are empty.
Clique and independence recurrences supply finite evaluation rules.
Sharper asymptotics and the cost of evaluating the formula as $n$
grows are separate questions.

## ASSUMED-UNVERIFIED

The preregistered literature screen leaves the full citation graph
and publication priority outside its searched scope unverified.
