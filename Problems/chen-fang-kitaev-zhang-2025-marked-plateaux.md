---
slug: chen-fang-kitaev-zhang-2025-marked-plateaux
bibkey: chenfangkitaevzhang2025multidimensional
doi: 10.1016/j.ejc.2025.104203
url: https://arxiv.org/abs/2411.02897v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/AdjacentExcedanceSet
---

# A bijection between maximal and additive plateau occurrences

## Problem

Chen, Fang, Kitaev and Zhang, *Patterns in Multi-dimensional
Permutations*, §5, p. 28, Problem 5.3, ask:

> Find a bijection between the plateaux under levMax and levSum in all (3, n)-permutations.

For each n ≥ 2, take two ordered permutation rows on
{0, …, n−1} and a marked left column i with i+1 < n.
The fixed index row contributes to neither level. The source occurrences
have equal column maxima at i and i+1. The target occurrences have equal
column sums there. Each qualifying mark gives a separate occurrence.
[arXiv v1, §5](https://arxiv.org/pdf/2411.02897v1#page=28) ·
[Accepted manuscript](https://strathprints.strath.ac.uk/93412/) ·
[Preregistration #45893](https://github.com/the-omega-institute/trureturing/issues/45893)

## Motivation

Corollaries 3.16 and 4.18 give the same total for the two occurrence
sets. The requested bijection explains this equality and the
construction also preserves the marked position. The frozen
adjacent-excedance result uses a transposition of positions to transport
conditions between permutation classes. Here the operation acts on
values. [Adjacent excedance set](../Blueprint/D5/S3/Combinatorics/Permutation/AdjacentExcedanceSet.md) ·
[Source and related work](../Library/PermutationPatterns/chenfangkitaevzhang2025multidimensional.md)

## Gap

The bounded search in #45893 found no public construction for Problem
5.3. The published Springer bijection of Chen, Li, Lin and Yan treats
Problem 5.1. The coverage of their cited manuscript in preparation
remains unverified. [Preregistration #45893](https://github.com/the-omega-institute/trureturing/issues/45893) ·
[Related Springer bijection](https://arxiv.org/abs/2501.00335v1)

## Route

Write x < y for the marked values in one row. Swap y and
x+n−y throughout that row. Both swapped values are above x
and below n, so the smaller entry and the orientation are preserved.
The new gap is n−y. A second application restores the full row.
Apply this operation separately to each row and keep the mark.

A maximal plateau occurs exactly when the row orientations are opposite
and the row maxima agree. After reflection, an additive plateau occurs
exactly when the row orientations are opposite and the row gaps agree.
The new gaps agree exactly when the original maxima agree. The
involution therefore restricts to the two occurrence sets in both
directions.

## Falsifier

A legal marked pair whose original maximal plateau test disagrees
with the reflected additive plateau test would falsify transport.
A row that fails to return after two applications at the same columns
would falsify the claimed inverse.

## Evidence

`swapRow_spec` checks the selected entries, strict orientations,
gap and exact fixed-point condition. `swapRow_involution` checks the
whole-row inverse law. `result` proves the transport in both directions
on every marked pair. `markedPlateauEquiv` constructs the equivalence
of the two actual subtypes by restricting the same map in each direction.
[Lean source](../D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.md)

## Triage

Tier 1. Problem 5.3 is a numbered question in the 2024 v1 and the
2025 accepted manuscript.

### What the settlement shows

- **Proved.** In `result`, the new gaps are n−y in each row.
  Equality of these gaps detects equality of the original maxima,
  and the two rows retain their orientations. The same transport
  proof works for any fixed pair of distinct columns.
- **Proved.** In `markedPlateauEquiv`, the two maps keep the mark,
  giving the correspondence separately at each position. The row
  action is fixed exactly when 2y = x+n by `swapRow_spec`.
  This holds for both rows at n = 2. For n < 2 there is no legal mark.
- **Proved in the source.** Corollaries 3.16 and 4.18 already give
  the common total. The bijection gives the requested explanation.
  The source's other enumerations have their own proofs.
- **Proved (counting argument).** For n ≥ 2, let A_L, D_L and P_L
  be the total counts of ascents, descents and plateaux under the
  level function L, with L either levMax or levSum. There are
  T = (n−1)(n!)² marked adjacent comparisons. Reverse both contributing
  permutation rows and send the zero-based left mark i to n−2−i.
  The fixed index row stays increasing and is omitted from both levels,
  so the operation exchanges the two compared levels and is an
  involution. Thus A_L = D_L, and the three comparison types partition
  the marked carrier, giving 2A_L + P_L = T. The equivalence
  `markedPlateauEquiv` gives P_Max = P_Sum, hence A_Max = A_Sum
  and D_Max = D_Sum. Substitution of the common plateau total
  (2n−1)n!(n−1)!/3 gives (3n²−5n+1)n!(n−1)!/6 for each ascent
  and descent total, as in (3.25) and (4.9). For n < 2 all three
  counts are zero by absence of legal marks. This is a mathematical
  deduction from the verified equivalence and reversal symmetry.
  Its counting argument has no separate Lean declaration in this
  settlement. [Corollary 3.16, pp. 18–19](https://arxiv.org/pdf/2411.02897v1#page=18) ·
  [Corollary 4.18, p. 28](https://arxiv.org/pdf/2411.02897v1#page=28)
- **Computed and explained.** The higher-dimensional direction in
  §5 admits a counterexample to the unrestricted extension of
  Problem 5.3. At d = 4, n = 2 there are three ordered contributing
  rows, each 01 or 10, and just one legal mark. Enumerating all
  eight triples using the definitions in §§2.1–2.2 gives six
  maximal plateau occurrences and zero additive ones. Both column
  maxima are 1 exactly in the six mixed triples. The two column
  sums always add to 3, which precludes equality of the integer
  sums. Thus the two marked occurrence sets have different
  cardinalities and cannot be in bijection at this parameter pair.
  The finite computation and elementary counting argument concern
  the source's max and sum functions with the fixed index row
  omitted. The arbitrary-distinct-column proof above has two
  contributing rows. [Source definitions](https://arxiv.org/pdf/2411.02897v1#page=5) ·
  [Section 5](https://arxiv.org/pdf/2411.02897v1#page=28)
- **Unresolved by this construction.** Which other higher-dimensional
  parameter pairs or restricted families admit such correspondences,
  and which alternative level functions support them, remain outside
  the settlement. The ascent and descent consequence concerns totals
  over marked occurrences. Correspondences preserving whole-permutation
  statistics or extending to longer patterns are also outside its
  proof. Problem 5.2 asks for the number of minimal permutations
  at d = 4 and odd n, and is a separate enumeration. Problem 5.1
  concerns the Springer-number bijection addressed by the related
  work cited in Gap. [Section 5](https://arxiv.org/pdf/2411.02897v1#page=28)

## ASSUMED-UNVERIFIED

Priority beyond the bounded search remains unverified. The
preregistration discloses GPT Pro's pre-registration report of
exhaustive tests for 2 ≤ n ≤ 6. Those tests have no accompanying
executable or certificate. [Preregistration #45893](https://github.com/the-omega-institute/trureturing/issues/45893)
