---
slug: chen-wang-zhang-2016-question-4-4-leaf-hyper-centroid
bibkey: chenwangzhang2016hyperwiener
doi: 10.48550/arXiv.1702.05303
url: https://arxiv.org/abs/1702.05303v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/TreeTransmission
---

# The leaf-to-hyper-centroid ratio in Chen–Wang–Zhang Question 4.4

## Problem

Question 4.4 asks whether every finite simple tree $T$ of order $n\ge 2$,
leaf $w$ and hyper-centroid $v\in C_w(T)$ satisfy equation (7),
$$
\frac{ww_T(w)}{ww_T(v)}\le
\frac{-2r^3+3nr^2-3r^2+3nr-r}{r^3-7r+6n}.
$$
The printed prescriptions are $r=\lfloor\sqrt{2n}\rfloor-1$ if
$0\le s\le k-4$ and $r=\lfloor\sqrt{2n}\rfloor$ if $k-3\le s\le 2k$.
The question closes with “with equality when T = T(n, r)?”
Here $ww_T(x)=\sum_{y\in V(T)}(d_T(x,y)^2+d_T(x,y))$ with shortest-path
distance, and $C_w(T)$ is the set of global minimizers over $V(T)$.
Definition 3.1 forms $T(n,r)$ by identifying the center of a star on
$n-r+1$ vertices with an endpoint of a path on $r$ vertices.
[Journal, §4.2, p. 756](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=12) ·
[arXiv v1, p. 9](https://arxiv.org/pdf/1702.05303v1#page=9)

## Motivation

Tree transmission sums distances from a vertex. The local hyper-Wiener
score adds the square of each distance, which changes the effect of
moving a branch on an endpoint score and the minimum score. The ratio
asks how large the score at a leaf can be relative to that minimum.
[Tree transmission](../Blueprint/D5/S3/Combinatorics/Graph/Distances/TreeTransmission.md)

## Gap

Question 4.4 repeats the branch guards in $k,s$ without giving a new
decomposition. Question 4.2 defines $4n=k^2+s$ with $k\ge1$ and
$0\le s\le 2k$. With that definition continued to order 32,
$128=11^2+7$ and $s=k-4=7$, so the first guard selects $r=7$.
The second guard starts at $s=8$. The Lean claim weakens the source
upper-bound assertion by allowing either printed $r$ for each tree
and each pair of vertices. Refuting this existential disjunction
refutes the literal upper bound at its prescribed branch and also covers
a reading that selects the other branch. The proposed equality clause
cannot repair the failed universal inequality.
[Journal, Question 4.2](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=10) ·
[Question 4.4](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=12)

## Route

Take vertices $0,\dots,31$, the path $0,1,2,3,4,5$, and the 26 edges
from $0$ to vertices $6,\dots,31$. The graph is connected with 31 edges,
hence a tree, and $w=5$ has degree one. For distinct vertices project
the attached leaves to $0$ and add one per off-path endpoint to the
absolute difference of the projected positions. The distance
certificate checks the diagonal, the edgewise unit bound and a
distance-decreasing step to every unequal target. The kernel-checked
comparison with every vertex gives $v=0\in C_w(T)$.

The path contributes $70$ to the score at each endpoint. The attached
leaves contribute $26\cdot2$ at $0$ and $26\cdot42$ at $5$, so the
scores are $122$ and $1162$. At $n=32$ the numerators and denominators
on the right of (7) are $4536$ and $486$ for $r=7$, and $5688$ and
$648$ for $r=8$. All three denominators in the comparison are positive.
In exact rational arithmetic,
$$
\frac{ww_T(5)}{ww_T(0)}
=\frac{1162}{122}=\frac{581}{61}>\frac{28}{3}>\frac{79}{9}.
$$

## Falsifier

A counterexample requires a tree of the specified order range, a leaf,
a global hyper-centroid and a strict violation of the selected bound.
The same tree and pair suffice for the permissive claim when both
comparisons are strict. Any smaller score than $ww_T(0)$ within this
tree would invalidate the centroid check.

## Evidence

The public preregistration attributes the proposed 32-vertex tree to
the Codex CLI seat that computed it while reviewing #45879. Lean proves
the tree, leaf, global minimum and strict comparisons in the proof of
`result : ¬ claim`. The accepted axiom closure is `propext`,
`Classical.choice` and `Quot.sound`.
[Preregistration #45899](https://github.com/the-omega-institute/trureturing/issues/45899) ·
[Lean source](../D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.md)

## Triage

Tier 1. This is a numbered question in a 2016 paper. The bounded
preregistration screen checked seven indexed citing titles and found
no apparent refutation of equation (7) in those titles. The paper's
own Table 2 already supplies two counterexamples to the literal
rule under the continued convention. The admission basis is the
stronger refutation of both choices on one tree.
[Preregistration #45899](https://github.com/the-omega-institute/trureturing/issues/45899) ·
[Citation index](https://www.semanticscholar.org/paper/2a71a7223358f68e8376fe9a0c1d0c6e03933738)

- **Computed.** With $4n=k^2+s$ and $0\le s\le2k$ from Question 4.2,
  the literal branches disagree with two values in Table 2.
  At $n=4$, $16=4^2+0$ selects $r=1$. On $S_4$ the leaf and
  hub scores are $14$ and $6$, so $7/3>B(4,1)=18/18=1$.
  The other printed value $r=2$ gives equality, with
  $B(4,2)=42/18=7/3$.
  At $n=8$, $32=5^2+7$ selects $r=4$. On $T(8,3)$ the far-leaf
  and hub scores are $68$ and $18$, so $34/9>B(8,4)=300/84=25/7$.
  The other printed value $r=3$ gives equality, with
  $B(8,3)=204/54=34/9$. Both hubs are global hyper-centroids.
  The other seven tabulated ratios agree with the literal bound,
  including the tie between $T(9,4)$ and $T(9,3)$.
  Every tabulated ratio satisfies at least one printed bound. The
  unique trees at orders 2 and 3 are $P_2$ and $P_3$, whose maximum
  ratios equal the literal bounds $1$ and $2$. Order 4 is therefore
  the least literal failure under this convention.
  [Journal, convention in Question 4.2](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=10) ·
  [Table 2 and equation (7)](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=12)
- **Proved.** The refutation holds within the proposed family of comets.
  At order 32 the shorter comet $T(32,6)$ gives $581/61$ at a leaf and
  a global hyper-centroid. This ratio exceeds both printed bounds on
  the same tree and pair. Every order-32 universal upper bound must
  be at least $581/61$.
  [Lean source](../D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.lean) ·
  [Journal, Definition 3.1](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=6)
- **Computed.** On $T(32,7)$ and $T(32,8)$ the hub minimizes the score.
  The far-leaf and hub scores are $(1512,162)$ and $(1896,216)$,
  giving $28/3$ and $79/9$ respectively. Shortening the path and
  attaching the freed vertices directly to the hub decreases the
  hub score proportionally more than the far-leaf score. The printed
  selection therefore misses a better parameter in its own family.
- **Proved in the paper.** Proposition 4.3 uses branch relocation to
  force degree two at every internal vertex on the leaf-to-hyper-centroid
  path of a maximizer. Its argument precedes and is independent of
  equation (7). The order-32 counterexample has this path property.
  [Journal, Proposition 4.3](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=11)
- **Unresolved here.** A maximization over comet parameters is a
  candidate replacement. An all-tree upper bound must also handle
  possible off-path components at the hyper-centroid allowed by
  Proposition 4.3. The exact order-32 maximum and the general sharp
  bound remain unresolved here. The separate minimum-ratio question
  and the leaf-to-leaf Question 4.2 have separate scopes.
  [Journal, Question 4.5](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=13) ·
  [arXiv v1, Question 4.6](https://arxiv.org/pdf/1702.05303v1#page=10) ·
  [Question 4.2 issue #45879](https://github.com/the-omega-institute/trureturing/issues/45879)

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded search and the least order
of a simultaneous failure of both printed bounds are unverified.
[Literature note](../Library/GraphMetrics/chenwangzhang2016hyperwiener.md)
