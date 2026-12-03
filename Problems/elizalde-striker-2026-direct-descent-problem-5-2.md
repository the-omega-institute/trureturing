---
slug: elizalde-striker-2026-direct-descent-problem-5-2
bibkey: elizaldestriker2026rowmotion
doi: 10.48550/arXiv.2611.41758
url: https://arxiv.org/pdf/2611.41758v1#page=25
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent.direct_transport
---

# Direct descent transport between natural labelings

## Problem

Elizalde and Striker, *Rowmotion on standard Young tableaux via chutes and ladders*,
arXiv:2611.41758v1, §5.2, printed and PDF page 25, Problem 5.2. [Pinned source](https://arxiv.org/pdf/2611.41758v1#page=25)

> For a given poset $P$ and two natural labelings $\omega$ and $\omega'$, find a direct bijection that takes $\mathrm{des}_\omega$ to $\mathrm{des}_{\omega'}$.

| Source clause | Lean counterpart |
| --- | --- |
| A finite poset of size $n$ | An arbitrary universe-polymorphic type `P` with `PartialOrder P`, equipped with a labeling to `Fin n`. The bijection gives finiteness and cardinality $n$. |
| Two natural labelings | `u v : Extension P n`, each an equivalence to `Fin n` with a monotonicity proof. |
| Linear extensions | `t : Extension P n` of the same poset. The reading word at position $i$ is `u.rank (t.rank.symm i)`. |
| Direct bijection | `directBijection u v` uses `canonicalPath u v` and the involution at each step. |
| Descent count | `direct_transport` gives equality of the full `descentPositions` finite sets. Their cardinalities agree. The indices in `Fin (n - 1)` convert to the paper's indices by adding one. |
| Empty and singleton cases | The second conjunct gives the identity for $n \le 1$. |

## Motivation

The exact construction and its scope are registered in [#37597](https://github.com/the-omega-institute/trureturing/issues/37597).
The local comparison invariant yields a bijection using only the two prescribed labelings and
the current input extension at each crossing.

## Gap

Stanley and Gessel give equidistribution. Elizalde's Proposition 7.2 already gives a bijection
via recursive correction over proper subsets. Adjacent-crossing connectivity is also known.
The specific transport law proved here acts at each crossing and preserves the full set of
descent positions. [Source and prior results](../Library/Descent/elizaldestriker2026rowmotion.md)

## Route

Process target positions from left to right. At position $k$, the target occupant has current
rank at least $k$. If its rank exceeds $k$, its predecessor has larger target rank. The pair is
incomparable because the current and target rankings order it in opposite ways. Its exchange
leaves all positions below $k$ intact and decreases the current rank of the target occupant.

For each such crossing, exchange its two elements in the input extension exactly when they are
adjacent there. If exchanged, the numerical reading word is unchanged. Otherwise the relative
comparison of the two crossed labels is absent from the adjacent comparisons, and both labels
have identical comparisons with every third label. The involutions in reverse order give the
inverse of the final map.

## Falsifier

A crossing of a comparable pair, a changed descent position, or a failure of the reverse
composition to recover its input would invalidate the corresponding construction claim.

## Evidence

The implementation is `D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent.lean`. The
indexed `Path u v` is a sequence of adjacent crossings with endpoint `v`.
`Crossing.transport` is an equivalence whose forward and inverse functions are the same
conditional exchange. `direct_transport` is the settling theorem.

## Triage

- **Proved.** The labelings determine a sequence of adjacent crossings. Their local involutions
  give a bijection that preserves every descent position, and therefore the descent count.
  The identity clause covers the empty and singleton cases.
  [Lean theorem](../D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent.lean#L346)
- **Source scope.** Problem 5.2 allows arbitrary finite posets. The paper discusses rowmotion in
  Problem 5.1 and the descending element-pair statistic after Problem 5.2. The paper notes that
  the distribution of the element-pair statistic can vary with the natural labeling.
  [Pinned source](https://arxiv.org/pdf/2611.41758v1#page=25)

## ASSUMED-UNVERIFIED

Exhaustive literature priority remains unverified. The full text of Faigle–Schrader's
*A combinatorial bijection between linear extensions of equivalent orders* was unavailable.
[Faigle–Schrader](https://doi.org/10.1016/0012-365X(86)90147-0)
