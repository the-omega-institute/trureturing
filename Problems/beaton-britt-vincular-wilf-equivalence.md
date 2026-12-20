---
slug: beaton-britt-vincular-wilf-equivalence
bibkey: beatonbritt2026poweredcatalan
doi: 10.48550/arXiv.2612.16039
url: https://arxiv.org/pdf/2612.16039v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.result
---

# The Vincular Patterns 13-24 and 24-13 Are Wilf-Equivalent

## Problem

> The following two vincular patterns are Wilf-equivalent:
>
> 13-24 ≡ 24-13.

Nicholas Beaton and Nathan Britt state this in Conjecture 6.1(2), §6.2, p. 18 of
*23-1-4 avoiding permutations and the powered Catalan numbers*. [arXiv:2612.16039v1](https://arxiv.org/pdf/2612.16039v1#page=18)

| Source clause | Lean counterpart |
| --- | --- |
| Every size | `n : Nat`, including zero |
| Permutations of `[n]` | Ordered lists `p` satisfying `p.Perm (List.range' 1 n)` |
| Two ordered, adjacent pairs | Zero-based positions `i, i+1, j, j+1` with `i+1 < j` and `j+1 < p.length` |
| Avoidance of `13-24` | No such positions satisfy `p[i] < p[j] < p[i+1] < p[j+1]` |
| Avoidance of `24-13` | No such positions satisfy `p[j] < p[i] < p[j+1] < p[i+1]` |
| Wilf equivalence | `Nat.card (Avoiders n false) = Nat.card (Avoiders n true)` |

## Motivation

Table 1 gives equal avoidance counts through size eight. Conjecture 6.1(2) asks
whether this equality holds in every size. [Primary source, Table 1](https://arxiv.org/pdf/2612.16039v1#page=4)

## Gap

The registered screen found only arXiv v1, no citing works in OpenAlex, and no
prior settlement in the inspected repository and issue indexes. [Preregistration #43709](https://github.com/the-omega-institute/trureturing/issues/43709)

## Route

1. Split the list into its maximal strictly increasing runs. Record each run by
   its word and the interval from its minimum to its maximum.
2. Reverse the order of the runs. Swap an adjacent pair when the left interval
   lies strictly below the right one. The decreasing measure counts all such
   ordered pairs. Disjoint swaps commute, and a competing swap on three
   consecutive runs rejoins by transitivity of strict separation. This gives a
   unique normal form with no ascent at a run boundary.
3. Each crossing uses ascents in distinct runs with overlapping value intervals.
   The swaps preserve their order, while reversal exchanges the two patterns.
   Reversing a swap path also reverses the direction of its swaps. Consequently,
   applying the full transformation twice recovers the original list.
4. The transformation preserves permutation of `[n]`. The inverse maps give
   an `Equiv`, and `Nat.card_congr` gives equality.

## Falsifier

A single size with unequal counts would refute the conjecture. For the proposed
bijection, failure of either inverse identity, loss of list-permutation
membership, or failure to exchange the exact avoidance predicates would
invalidate the construction.

## Evidence

`D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.result` is the exact
equality of the two cardinalities. The expanded predicates and the equality
were checked in Lean 4.35.0. Both avoider types are finite since their underlying
lists belong to the finite enumeration of permutations of `List.range' 1 n`.

## Triage

`theorem`. The named external target is Conjecture 6.1(2), preregistered in
[#43709](https://github.com/the-omega-institute/trureturing/issues/43709).
The admission basis is `open-problem-resolution`. The result uses
`Nat.card_congr` on the equivalence built by the private run-normalization
proof. The use classification is `none` because the construction is uniform
in the size.

### What the settlement shows

The interval-swap construction proves the exact equality by pairing the two
classes. Internally the involution exchanges avoidance on arbitrary finite lists
of naturals, including lists with repeated values. Restriction to permutations
of `[n]` gives the result above. The settlement covers part (2) of Conjecture
6.1 and leaves part (1) outside its scope. Theorem 1.5 concerns a separate
Wilf class.

## ASSUMED-UNVERIFIED

Worldwide priority and completeness of the literature screen remain unverified.
