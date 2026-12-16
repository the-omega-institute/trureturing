---
slug: davila-2026-unbounded-damage-ratios
bibkey: davila2026zombiedamage
doi: 10.48550/arXiv.2607.16382
url: https://arxiv.org/abs/2607.16382
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.result
---

# Davila’s unbounded damage ratios

## Problem

For each integer $r\ge 3$, let $c_r$ be the supremum of
$\operatorname{zdmg}(G)/\operatorname{dmg}(G)$ over finite connected graphs
with positive ordinary damage and with no induced $K_{1,r}$. Problem 23 asks
whether these suprema are finite and, if they are, how they grow.
[Problem 23](https://arxiv.org/html/2607.16382v1#Thmtheorem23)

## Resolution

For each natural $B$ there is a finite connected claw-free graph $G$ with
$0<\operatorname{dmg}(G)$ and
$B\operatorname{dmg}(G)<\operatorname{zdmg}(G)$. Use the cycle of order $5m$
with $m=B+2$ and add all edges among the vertices with residue $0$ or $4$
modulo five. This gives $\operatorname{zdmg}(G)=5m$ and
$1\le\operatorname{dmg}(G)\le3$.
[Lean theorem](../D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage.lean) ·
[Game model](../D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.lean)

Every induced $K_{1,r}$ for $r\ge3$ contains an induced claw. The same graphs
therefore occur in each class defining $c_r$. Their ordinary damage is
positive, so division gives ratios exceeding every natural $B$ and hence
$c_r=+\infty$ for every $r\ge3$.
