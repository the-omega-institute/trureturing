---
slug: vasilev-2026-cycle-cube-interior-maximizers
bibkey: vasilev2026cyclepowers
doi: 10.55630/mem.2026.55.078-084
url: https://arxiv.org/abs/2601.06912v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification
  - D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation.graphPower
---

# Maximizers of induced edges in the cube of a cycle

## Problem

After Theorem 1 on printed p. 79, Vasilev writes, “Note that Theorem 1 does not provide the classification of maximizers, which remains an open question.” Fix the power at three. For each cycle length $n\ge8$ and each size $4\le k\le n-4$, characterize the $k$-vertex sets that induce the largest number of undirected edges in $C_n^3$. Two distinct vertices are adjacent in the cube when their shortest-walk distance in the base cycle is at most three. [Vasilev, p. 79](https://smb.math.bas.bg/mem/index.php/memjournal/article/download/233/187#page=2) · [Versioned text](https://arxiv.org/html/2601.06912v1#S1.p4.1) · [Library note](../Library/AdjacencyProduct/vasilev2026cyclepowers.md)

## Motivation

Theorem 1 gives interval optimality. In this size range there are $k-1$, $k-2$ and $k-3$ forward edges of lengths one, two and three in a cyclic interval. The eight-cycle shows why the classification needs a separate case. Its cube is complete except for the four antipodal pairs. [Qualified problem #38966](https://github.com/the-omega-institute/trureturing/issues/38966) · [Vasilev, p. 79](https://smb.math.bas.bg/mem/index.php/memjournal/article/download/233/187#page=2)

## Gap

The preceding theorem supplies the optimum $3k-6$ and an attaining interval. The equality condition for arbitrary subsets is the open clause. Makai, Pasch, Petrova and Schiller give a parallel interval-optimality result for $r\ge4$ on sufficiently large cycles. The related spectral follow-up uses the isoperimetric bound. Neither comparison gives the cube equality classification in this dossier. [Makai–Pasch–Petrova–Schiller, Lemma 10](https://arxiv.org/html/2502.14515v1#Thmtheorem10) · [Spectral follow-up](https://arxiv.org/html/2601.17519v2#S1.p6.1)

## Route

Give each induced edge its unique forward start at a step of length one, two or three. Let $b$ count occurrences of $01$ in the cyclic membership word, $T$ the runs of length at least three, and $L$ the boundaries between two runs both of length at least two. Splitting and translating counts of short cyclic patterns gives
$$
e(U)+2b+T+L=3k.
$$
One rise gives an interval and deficit six. Two rises give $T+L\ge3$, so their deficit is at least seven. With three rises, a deficit of six forces $T=L=0$. Each color then has at most one run of length two, so the size bounds force $n=8$. Four or more rises give deficit at least eight. At $n=8$ the antipodal matching determines when a four-set induces all six possible edges.

## Falsifier

An admissible set above the bound, an unlisted equality case, or a listed set below the bound would falsify its respective clause. A size without an attaining set would falsify attainment.

## Evidence

The Lean theorem `classification` proves $e(U)\le3k-6$. For $n\ge9$, equality holds exactly for cyclic intervals. For $n=8$, equality holds exactly for sets choosing one vertex from each antipodal pair. The theorem `attains_bound` supplies an attaining interval at every admissible size. The Lean length parameter is $n=m+8$ with $m\in\mathbb N$. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.lean)

## Triage

Theorem for the stated interior range of the third power. Other powers and sizes outside this range lie outside this resolution. [Qualified problem #38966](https://github.com/the-omega-institute/trureturing/issues/38966)

## ASSUMED-UNVERIFIED

The bounded screen checked Vasilev's versioned paper, the cited parallel result, the spectral follow-up, an arXiv query for “isoperimetric” and “powers of cycles,” and eight Crossref bibliographic hits. The screen found no covering equality classification. OpenAlex citation retrieval was rate-limited, so forward citation coverage and exhaustive historical priority remain unverified. [Prior-results record in #38966](https://github.com/the-omega-institute/trureturing/issues/38966)

The two cube endpoint registrations are validated. The eight publicized square lemmas have pending registrations. [Registration follow-up](https://github.com/the-omega-institute/trureturing/issues/39000)
