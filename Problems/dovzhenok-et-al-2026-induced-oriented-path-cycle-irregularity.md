---
slug: dovzhenok-et-al-2026-induced-oriented-path-cycle-irregularity
bibkey: dovzhenoklukashenkomikhalevfiliuta2026inducedpaths
doi: 10.48550/arXiv.2609.24707
url: https://arxiv.org/abs/2609.24707v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation
---

# Existence of induced-copy irregular oriented paths and cycles

## Problem

Dovzhenok, Lukashenko, Mikhalev and Filiuta, *On infinite families of [P_n]-irregular graphs*, arXiv:2609.24707v1, §7, p. 20, ask for the existence of “[F]-irregular oriented graphs where F is a directed path or a directed cycle, both of order n ≥ 3.”

### Statement echo

For every integer $n\ge3$ and each consistently directed pattern $F=P_n$ or $F=C_n$, there exists a finite simple oriented host $G$ of order at least two such that
$$
d_{[F],G}(v)=\bigl|\{S\subseteq V(G)\mid v\in S,\ G[S]\cong F\}\bigr|
$$
is injective in $v$. The host can depend on both $n$ and the pattern choice. The induced graph retains all directed arcs on the selected vertex set. Each vertex set counts once, including for cycles with multiple rotational isomorphisms. The paper's Definition 1 and Section 2 give the induced degree and nontriviality conventions. The directed cycle convention is specified by reference [7]. [Question](https://arxiv.org/pdf/2609.24707v1#page=20) · [Definitions](https://arxiv.org/pdf/2609.24707v1#page=2) · [Oriented graph convention](https://arxiv.org/pdf/2512.05487v2#page=2)

## Motivation

Induced-copy degrees distinguish vertices when ordinary degrees cannot. Adding arcs can destroy induced copies, making a count based on ordinary subgraphs inadequate. The layer construction treats the two patterns by the same transition matrices and controlled closure arcs. The frozen totally colored disconnected-pattern result illustrates a distinct ordinary-subgraph counting mechanism. [Related repository result](https://github.com/the-omega-institute/trureturing/pull/39693)

## Gap

The earlier ordinary-cycle result already resolves the directed triangle case. A triangle has an arc on every unordered pair, and simplicity and asymmetry prevent extra arcs. Ordinary quadrangle and longer-cycle counts can include chorded cycles. A directed quadrangle with an extra diagonal, for example, contributes one ordinary quadrangle and zero induced quadrangles on its four vertices. The tournament result also covers directed triangles. The registered bounded search located no resolution of the remaining induced cases. [Theorems 3, 6 and 7](https://arxiv.org/pdf/2512.05487v2) · [Tournament theorem](https://arxiv.org/pdf/2611.02760v1#page=2) · [Registration #45465](https://github.com/the-omega-institute/trureturing/issues/45465)

## Route

Use $n$ independent layers with only forward arcs between consecutive layers, selected by Boolean matrices $M_i$. For the cycle add the complete last-to-first wrap. Every directed path copy must visit the layers in forward order, and every directed cycle copy projects to a rotation of the entire cyclic order. A qualifying vertex set therefore determines exactly one transversal, and each valid transversal gives a qualifying induced subset. At a specified vertex, the bijection restricts to transversals passing through that vertex. Writing $a_i$ for the row vector of prefix counts and $b_i$ for the column vector of suffix counts,
$$
a_1=\mathbf 1^\top,\quad a_{i+1}=a_i M_i,\quad b_n=\mathbf 1,\quad b_i=M_i b_{i+1},
\qquad d(i,j)=a_i(j)b_i(j).
$$
For $n=3,4,5$, the widths are $(3,6,5)$, $(3,6,5,1)$, $(2,2,2,3,2)$. The degree rows in those three witnesses are as follows.

- $(14,19,16),(9,12,3,4,6,15),(10,8,7,13,11)$.
- the same first three rows followed by $(49)$.
- $(7,12),(5,14),(4,15),(3,6,10),(8,11)$.

For $n=k+5$, $k\ge1$, use two vertices per layer with transitions $U,L,U^k,L,L$ (the exponent means repetition), where $U$ has rows $(1,1),(0,1)$ and $L=U^	op$. For $0\le i\le k$, the middle rows are $(9(k-i)+3,9i+6)$. The eight remaining values are $3k+\{1,2,4,5\}$ and $6k+\{4,5,7,8\}$. Middle rows are separated by residues modulo 9, and their entries have residue zero modulo 3, unlike all exterior entries. The exterior groups are separated by $3k-1\ge2$. All values are positive. This proof includes $k=1$ and uses the separate small witness at $n=5$.

## Falsifier

A failure of either direction of the copy/transversal bijection, an uncounted induced copy, multiplicity from rotational isomorphisms, or a repetition or zero in an asserted degree row would invalidate the construction. The finite certificates verify all vertices for both patterns in the small cases. The symbolic proof covers every $k\ge1$ and establishes the actual degree counts, positivity and injectivity.

## Evidence

The checked packet supplies an existence theorem, its source-bound Reg report, and an exact transport check. The candidate awaits independent mirror and pre-freeze review.

## Triage

Tier 1 external question. The earlier directed-triangle result covers the cycle at order three. The proposed endpoint covers both patterns on the full stated domain.

## ASSUMED-UNVERIFIED

Priority beyond the bounded literature search, minimum host orders, and infinite families remain unverified for the general induced oriented cases.
