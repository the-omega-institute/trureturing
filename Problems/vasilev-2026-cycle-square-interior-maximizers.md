---
slug: vasilev-2026-cycle-square-interior-maximizers
bibkey: vasilev2026cyclepowers
doi: 10.55630/mem.2026.55.078-084
url: https://arxiv.org/abs/2601.06912v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation.graphPower
---

# Maximizers of induced edges in the square of a cycle

## Problem

Vasilev writes on printed p. 79, “Note that Theorem 1 does not provide the classification of maximizers, which remains an open question.” Take the precise subcase $s=2$, $n \ge 6$ and $3 \le k \le n-2$. For every $k$-set $U$ of vertices of $C_n$, characterize when the number $e(U)$ of undirected edges induced in $C_n^2$ equals the maximum. The square joins distinct vertices whose shortest-walk distance in the base cycle is at most two. [Vasilev, p. 79](https://smb.math.bas.bg/mem/index.php/memjournal/article/download/233/187#page=2) · [Question quotation in arXiv HTML](https://arxiv.org/html/2601.06912v1#S1.p4.1) · [Library note](../Library/AdjacencyProduct/vasilev2026cyclepowers.md)

## Motivation

Theorem 1 gives one maximizing shape across cycle powers. The six-cycle example on p. 79 shows that the equality cases can include a different shape. The square already has a second family of exceptions when exactly two vertices are omitted. [Vasilev, p. 79](https://smb.math.bas.bg/mem/index.php/memjournal/article/download/233/187#page=2) · [Qualified problem #38831](https://github.com/the-omega-institute/trureturing/issues/38831)

## Gap

Vasilev’s Theorem 1 gives the square optimum $2k-3$ in this range. A cyclic interval has $k-1$ edges at distance one and $k-2$ at distance two. The classification must also account for every maximizing set with more than one run. [Vasilev, Theorem 1, p. 79](https://smb.math.bas.bg/mem/index.php/memjournal/article/download/233/187#page=2)

Makai, Pasch, Petrova and Schiller prove a parallel interval-optimality result for a fixed power $r \ge 4$ of a sufficiently large cycle. For each vertex count, an interval induces at least as many edges as any subgraph on that many vertices. [Makai–Pasch–Petrova–Schiller, §3.1, Lemma 10](https://arxiv.org/html/2502.14515#S3.SS1)

## Route

Each induced edge has a unique forward start of step one or two. Write $N(w)$ for the number of cyclic occurrences of a binary word $w$ in the membership word of $U$. Splitting the forward edge counts by membership gives
$$
e(U)+N(01)+N(001)+N(011)=2k.
$$
There is at least one $01$. If there is exactly one, the sole zero run and the sole one run have lengths at least two and three respectively, so $N(001)=N(011)=1$. If there are two occurrences of $01$, at least one one run has length at least two and contributes an $011$. If there are three or more occurrences of $01$, they already contribute at least three to the deficit.

At equality with two occurrences of $01$, the word has no $001$, so its two zero runs are singletons. Exactly one $011$ means one one run is a singleton between the two zeros, so the omitted vertices are at distance two. At equality with three occurrences of $01$, both $001$ and $011$ are absent and all runs are singletons, so $n=6$ and $k=3$. Each of these patterns has deficit three.

## Falsifier

An admissible $U$ with more than $2k-3$ induced edges, an unlisted $U$ with exactly that count, or a listed $U$ with a different count would falsify the corresponding clause. A maximum strictly less than $2k-3$ for some admissible size would falsify attainment.

## Evidence

The Lean theorem `classification` proves $e(U) \le 2k-3$ and equality if and only if one of the following holds.

- $U$ is a cyclic interval of size $k$.
- $k=n-2$ and the two omitted vertices have base-cycle distance two.
- $n=6$, $k=3$ and $U$ is one of the two alternating triples.

The theorem `attains_bound` gives a consecutive attaining set for every admissible $n,k$. The Lean indices use $n=m+6$ for arbitrary natural $m$. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.lean)

## Triage

Theorem. The qualified square subcase is proved. The broader classification asked on p. 79 remains open in this dossier outside $s=2$, $n \ge 6$ and $3 \le k \le n-2$. [Vasilev, p. 79](https://smb.math.bas.bg/mem/index.php/memjournal/article/download/233/187#page=2)

## ASSUMED-UNVERIFIED

Exhaustive historical priority is unverified. The directly compared results establish the value or an attaining interval, and the published forward citation search is incomplete. [Literature scope in #38831](https://github.com/the-omega-institute/trureturing/issues/38831)
