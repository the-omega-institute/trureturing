---
slug: lin-fu-2021-four-statistic-bijection
bibkey: linfu2021inversionascent
doi: 10.1016/j.ejc.2020.103282
url: https://arxiv.org/html/2003.11813v1#S4.Thmtheorem2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFu_conjecture_4_2
---

# Lin and Fu’s four-statistic conjecture

## Problem

> The quadruple (rmin, lmin, rmax, asc) on Sₙ(23-1-4) has the same
> distribution as (zero, max, rmin, rep) on Iₙ(110).

Lin and Fu state Conjecture 4.2 in §4, p. 11 of arXiv:2003.11813v1.
They report a Maple check for 1 ≤ n ≤ 9. Beaton and Britt restate it
as Conjecture 1.4 in §1.1 of their v2 preprint.
[Lin and Fu, Conjecture 4.2](https://arxiv.org/html/2003.11813v1#S4.Thmtheorem2) ·
[Beaton and Britt, Conjecture 1.4](https://arxiv.org/pdf/2612.16039v2#page=3) ·
[Issue #45941](https://github.com/the-omega-institute/trureturing/issues/45941)

| Source clause | Lean counterpart |
| --- | --- |
| Every order | `n : Nat`, including zero |
| Permutation avoidance | `Avoiders n` consists of lists permuting `List.range' 1 n`. It excludes `i+1 < j < k` with `p[j] < p[i] < p[i+1] < p[k]`. |
| Inversion-sequence avoidance | `Sequences n` consists of length-`n` lists with `e[i] ≤ i` at zero-based positions. It excludes a sublist `[a,a,b]` with `b < a`. |
| Ordered permutation statistics | Strict right minima, strict left minima, strict right maxima, adjacent ascents |
| Ordered sequence statistics | Zeros, positions with `e[i] = i`, strict right minima, positions whose value occurred earlier |
| Joint distribution | `linFu_conjecture_4_2` gives one `Equiv` preserving the ordered quadruple pointwise. |

## Motivation

The three-coordinate projection is Theorem 1.6 of Beaton and Britt. The
remaining comparison couples permutation right maxima to strict sequence
right minima while retaining the other three coordinates in the same
equivalence. [Theorem 1.6](https://arxiv.org/pdf/2612.16039v2#page=3)

## Gap

The missing comparison pairs permutation right maxima with strict inversion-sequence
right minima. The construction has to realize it jointly with the three
coordinates already treated by Beaton and Britt.

## Route

Split at the minimum and standardize both factors while retaining their ordered
label sets. The canonical cut of a Callan tree gives inverse factor data. The
threshold correction sends a legal source trace to a legal target trace and
identifies the corrected D count with the original C count before grafting. At threshold zero the two
carriers are the unrestricted avoidance and tree classes. Composition with the
inverse sequence-to-tree equivalence identifies the four coordinates. The tree
readouts are root degree, depth of the largest label, the threshold-zero
weighted count and number of leaves minus one.

## Falsifier

A failure of either inverse law, of either exact avoidance condition, or of any
coordinate at any order would invalidate this construction. A discrepancy in
the cardinalities of a single quadruple fiber would refute the published claim.

## Evidence

The Lean construction gives an equivalence of the two exact carriers at every
natural order and proves the pointwise equality of the four-tuples. Both
inverse laws follow from the equivalence, and order zero is included.
[Lean result](../D5/S3/Combinatorics/Permutation/LinFu/Bijection.lean)

## Triage

Theorem. The matching statistic tuple partitions both carriers into fibers at
each order. Restricting the equivalence to any one tuple gives a bijection of
those fibers. The first coordinate gives the right-to-left minimum and zero
equidistribution that Lin and Fu state as an equivalent form of Conjecture 4.1.
Keeping coordinates one, two and four recovers the three-statistic
equidistribution in Beaton and Britt’s Theorem 1.6. For coordinate three,
`treeEquiv_strictRmin_C_zero` identifies strict sequence right minima with the
threshold-zero count on the same tree that encodes permutation right maxima.
[Lin and Fu, §4](https://arxiv.org/pdf/2003.11813v1#page=11) ·
[Beaton and Britt, Theorem 1.6](https://arxiv.org/pdf/2612.16039v2#page=3)

## ASSUMED-UNVERIFIED

Complete forward-citation coverage is unverified. The local literature
record checks Lin and Fu’s original statement, the three-coordinate projection
in Beaton and Britt v2, and the repository’s related Wilf-equivalence results.
