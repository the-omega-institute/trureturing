---
slug: lin-2026-interval-edge-coloring-order-23
bibkey: lin2026takagi
doi: 10.48550/arXiv.2612.05310
url: https://arxiv.org/abs/2612.05310v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.exactOptimum23
---

# Lin’s equality question at order 23

## Problem

Yu-Chia Lin asks in §11 of *The Takagi Function and the Maximum Span of Interval Edge-Colorings* which odd orders satisfy $M(n)=W^*(n)$, beginning at $n=15$. This dossier concerns $n=23$. The model uses simple graphs on exactly 23 vertices, including disconnected graphs and isolates. A coloring of span $s$ uses every color from $1$ to $s$ and has a proper consecutive incident palette at each nonisolated vertex. [Lin v1, §11, printed p. 31](https://arxiv.org/html/2612.05310v1#S11)

## Motivation

The order-23 case tests whether the upper bound from the Takagi comparison is attainable by a simple graph.

## Gap

Lemma 3.6 gives $D(23)=5$, so $W^*(23)=2\cdot23-2-5=39$. Theorem 1.2 gives $38\le M(23)\le39$. Order 23 lies outside both odd-order equality families in that theorem. [Lin v1, Theorems 1.1–1.2 and Lemma 3.6](https://arxiv.org/pdf/2612.05310v1)

## Route

For a hypothetical span-39 coloring, let $C$ be the cut potential, $H=C(23)$, $Z_x=3x-C(x)$ and $A_x=2047\cdot\frac{23}{2}T(x/23)$. The guarded second differences of $A$ are at most $2047$ times the step. The pointwise comparison gives $A_x\le89(xH-23C(x))$. With $C(1)=0$, $C(22)=H-5$ and $A_1=A_{22}=5027$, this gives $5027\le89H$ and $5027\le89(115-H)$, hence $H\in\{57,58\}$. It also gives the integer lower bounds

$$
Z_x\ge L_x=\left\lceil\frac{A_x+89(69-H)x}{2047}\right\rceil.
$$

At an interior cut, a candidate width $w$ has step $s=\max(1,w)$ and demand $d(w)=2$ for $w=0$ and $d(w)=w$ otherwise. From $Z_x\le u$, the triangular inequality requires $2u-L_{x-s}-L_{x+s}\ge d(w)$. Each row checks all widths $0\le w\le\min(x,23-x)$ and uses the remaining width and the same inequality to bound a neighbor. The shared rows start at $Z_1=3$ and $Z_{22}=71-H$. Cuts $1,2,4$ force widths $1,2,4$ and pass upper bounds $5,8,12$ to cuts $2,4,8$. Cuts $22,21,19$ force widths $1,2,4$ and pass upper bounds $72-H,73-H,73-H$ to cuts $21,19,15$.

For $H=57$ the seventh row forces $b_8=8$, giving the window $[8,19]$ with upper bounds $Z_8\le12$ and $Z_{19}\le16$. For $H=58$ the seventh row forces $b_{15}=8$, giving $[4,15]$ with $Z_4\le8$ and $Z_{15}\le15$. In each window $y-x=11<8+4$, so the order-only consequence of Lin’s Theorem 11.1 bounds the color count by $22$. The boundary slope sum $Z_x-Z_{x-1}+Z_y-Z_{y+1}$ equals $24$ minus that count and is therefore at least $2$. The lower bounds at the two exterior cuts give upper bounds $(12-11)+(16-16)=1$ and $(8-7)+(15-15)=1$, respectively. [Lin v1, §3 and Theorem 11.1](https://arxiv.org/pdf/2612.05310v1)

The witness consists of the 231 edges of $K_{22}$ colored with span 37 and one pendant edge of color 38. A coloring of any span at least 39 would truncate to the first 39 colors on the same vertex set, contradicting the obstruction.

## Falsifier

A simple interval edge-coloring on 23 vertices with span 39 would contradict the upper bound. The attaining edge list must use all 38 colors and satisfy the simple-graph and interval-coloring conditions.

## Evidence

The Lean theorem `IntervalOrder23.exactOptimum23 : IsGreatest {span : Nat | Nonempty (IntervalColoring.Coloring 23 span)} 38` combines `witness38`, obtained from `certificateAccepted_edges` by checker soundness and the typed builder, with `span_le38`, which applies `noColoring39` after `Coloring.truncate` at 39. [Theorem source](../D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.lean)

## Triage

The exact value is $M(23)=38<W^*(23)=39$. The result settles the order-23 instance of the odd-order equality question.

## ASSUMED-UNVERIFIED

Literature coverage beyond Lin v1 is unverified.
