---
bibkey: elizaldestriker2026rowmotion
authors: Sergi Elizalde; Jessica Striker
year: 2026
title: Rowmotion on standard Young tableaux via chutes and ladders
doi: 10.48550/arXiv.2611.41758
url: https://arxiv.org/pdf/2611.41758v1#page=25
claim: Problem 5.2 asks for a direct bijection on the linear extensions of a finite poset that transports descent counts across two natural labelings.
strata_touched:
  - D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent
license: citation-only
triage: anchor
---

## Verified locator

- https://doi.org/10.48550/arXiv.2611.41758
- https://arxiv.org/pdf/2611.41758v1#page=25

## Source statement

Problem 5.2, §5.2, printed and PDF page 25.

> For a given poset $P$ and two natural labelings $\omega$ and $\omega'$, find a direct bijection that takes $\mathrm{des}_\omega$ to $\mathrm{des}_{\omega'}$.

On page 24 a linear extension is an order-preserving bijection to the chain of positions, and
a natural labeling is a particular linear extension. The set-valued statistic records positions
of strict decreases in the reading word. The count is its cardinality. The item following
Problem 5.2 defines a distinct statistic with pairs of poset elements as values.

## Prior results

The paper credits Stanley's *Enumerative Combinatorics*, volume 1, Theorem 3.15.8, for
descent-count equidistribution by P-partitions, and Gessel's quasisymmetric functions for
descent-set equidistribution. Elizalde's Proposition 7.2 constructs a descent-set bijection
using recursive correction over proper subsets of a prescribed descent set.
[Elizalde, arXiv:2501.07573v2, Proposition 7.2](https://arxiv.org/pdf/2501.07573v2#page=25)

Connectivity via adjacent crossings of incomparable elements is also established.
[Chiang et al., Proposition 2.9](https://arxiv.org/pdf/2302.12425v2)
[Ayyer–Klee–Schilling, Proposition 4.1](https://arxiv.org/pdf/1205.7074)

The direct construction fixes the label crossings before taking an input extension. Its local
involution preserves each descent position across a crossing, so the global equality follows
by composition.
