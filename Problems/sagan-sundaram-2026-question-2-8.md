---
slug: sagan-sundaram-2026-question-2-8
bibkey: sagansundaram2026questiontwoeight
doi: null
url: https://arxiv.org/pdf/2506.23355v3#page=11
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions
---

# Sagan and Sundaram’s Question 2.8

## Problem

Question 2.8 asks whether the ordered divisible partition poset admits
an EL-labeling. The paper takes $d \ge 1$ and $m \ge 0$. At positive
ground size the nonbottom elements are the ordered partitions of $[dm]$
whose block sizes are multiples of $d$. Coarsening merges adjacent blocks.
The bottom lies below every such partition. At $m=0$ the poset consists
only of its bottom. An EL-labeling gives one label to each cover
and picks out a unique rising maximal chain in every closed interval.
That chain must be strictly lexicographically first. [Question 2.8,
arXiv:2506.23355v3, §2](https://arxiv.org/pdf/2506.23355v3#page=11) ·
[Preregistration #45950](https://github.com/the-omega-institute/trureturing/issues/45950)

## Motivation

The recursive atom ordering in Theorem 2.7 concerns the same order.
An explicit cover labeling simultaneously controls the rising and
lexicographic conditions at both bottom and nonbottom intervals.
The existing Möbius order uses the same proper prefix cuts. [Source note](../Library/PermutationPatterns/sagansundaram2026orderedsetpartitions.md)

## Gap

A whole-poset labeling must agree on edges shared by different
intervals. In the divisible restriction, two successive prefixes in
an atom can differ by an entire $d$-element block, which changes the
bottom-cover labels and first-merge comparisons.

## Route

Let $n=dm$ and $N=\binom n2$. A merge from a $k$-block partition has
strict label $m-k+b$ at a bad cut and $N-g$ at a good cut, where $b$
and $g$ count cuts of the corresponding kind strictly to its right.
A bad cut admits an inversion across its adjacent blocks. Subtract
$m-k$ to get the weak label. Both bottom labels count inversions
across the atom's blocks.

Above a nonbottom lower endpoint the native interval is already
contained in the restriction. Transfer the greedy proof through an
order-preserving relabeling of its bad labels. From bottom, list each
target block in increasing order and group each listing into
consecutive groups of $d$. The resulting atom uniquely minimizes the
bottom label. Feasible first merges increase that label. Every other
atom has a feasible bad first merge and a rising suffix would have
to start with such a merge, which decreases the label.

## Falsifier

A competing rising chain or a competing smaller or equal word in
any closed interval would defeat the corresponding labeling claim.
For the proposed construction the witnesses would be two distinct
maximal chains at the same endpoints, compared with the same global
function on covers. In an interval with equal endpoints the only
chain has an empty word.

## Evidence

`Rossi.SaganDivisible.sagan_sundaram_question_2_8` supplies both
labelings for every natural $d,m$. The same maximal chain works for
strict rise under the first and weak rise under the second. Both
words are strictly lexicographically first. The theorem also
prescribes the two bottom labels and the two nonbottom labels
globally. When $dm=0$ the poset is a singleton. This extends the paper’s
singleton convention to $d=0$. The positive-size cut order agrees with
the existing Möbius model by `Rossi.SaganDivisible.mobiusOrderIso`.
Rossi gives the native conjecture and finite evidence in §8.4. The
transfer uses the repository theorem `Rossi.GreedyIntervals.strict_el_above_bottom`.
[Rossi’s conjecture](https://arxiv.org/html/2611.25741v1#S8.SS4) ·
[Native greedy proof](../Blueprint/D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals.md)

## Triage

`theorem`. Question 2.8 is a named problem in the cited paper.
The formal proof gives global labels on the poset in the question
and includes both conventions for rising chains.

## ASSUMED-UNVERIFIED

Publication priority beyond the existing bounded source and citation
checks remains unverified. The explicit divisible-label construction
and transfer proof are repository-derived.
