---
slug: mamede-santos-soares-2026-conjecture-five-one
bibkey: mamede2026commutation
doi: 10.48550/arXiv.2601.09395
triage: theorem
motivation_gids:
  - D5/S1/Words/Permutations/MamedeShapeExtraction
  - D5/S1/Words/Permutations/MamedeConditionalConverse
---

# Mamede–Santos–Soares Conjecture 5.1

## Problem

For every $n\geq 1$ and every $\sigma\in S_{n+1}$, Conjecture 5.1 asks whether
the number of one-element commutation classes of reduced adjacent-transposition
words for $\sigma$ belongs to $\{0,1,2,4\}$. Theorem 3.9 proves the upper bound
four. [Section 5 of arXiv:2601.09395v1](https://arxiv.org/pdf/2601.09395v1)

Lean follows the paper's reduced-word definitions, counting the empty word
as the unique reduced representative of the identity. For $n=1$, the identity
and the single adjacent transposition therefore each have one singleton
class, whereas v1 Table 1 lists one permutation with zero and one with one.
Both counts lie in the conjectured set.

## Motivation

The frozen first-orientation deletion result gives a bijection of actual
consecutive reduced word fibres with a positive length drop. Such a bijection
preserves the exclusion of three under induction as well as the upper bound.

## Gap

The local Lean theorem `singleton_commutation_class_count` proves the full
statement for the finite subtype of singleton classes in the commutation
quotient for every natural rank, including zero. Specializing to positive
ranks gives Conjecture 5.1. [Research issue #10285](https://github.com/the-omega-institute/trureturing/issues/10285)

## Route

An equivalence identifies singleton classes with consecutive reduced words.
Extreme strand trajectories supply the orientation and the initial runs.
When the extreme positions are exchanged, every word has at least one
eligible endpoint slot, each with at most one representative. Choosing one
eligible slot for each word gives an injection into the four slots. Exactly
three words force two opposing extremes at the same end. For a final-end
pair, reverse both words and apply the same starting-extreme argument to the
inverse permutation. Either case forces a permutation involution. A fixed
word under reversal then forces the outer transposition, which has at most
two singleton representatives.

For the other orientation, an endpoint run of one letter forces uniqueness.
In the interior case the forced runs join to the source excursion. When
`j < i`, their outer words are separately determined. When `i ≤ j`, the
three segment lengths have a strict middle maximum. This supplies the
nonoscillating witness for the frozen deletion equivalence. Induction over
strictly shorter words establishes the exact count restriction.

## Falsifier

A permutation with a singleton class count outside $\{0,1,2,4\}$ would
contradict the stated theorem.

## Evidence

`Mamede/CommutationClasses.lean` proves the quotient correspondence and
finiteness. `Mamede/ExcursionSpikes.lean` supplies the nonoscillating witness.
`Mamede/SingletonCount.lean` proves the count restriction using the frozen
shape and deletion theorems.

### Registration

Two public helper theorems have unfinished four-slot escape audits under
[issue #36745](https://github.com/the-omega-institute/trureturing/issues/36745).

- `CommutationClasses.adjacent_position` requires a source-selected readout of
  `adjacent n k` in `Equiv.Perm (Fin (n + 1))` for the full natural-number
  telescope. The missing binding must establish the equality with the swap
  of `position n k` and `position n (k + 1)`, actual positivity, a rejected
  realization, whole-family sensitivity and dependence on the selected
  observation, including the degenerate ranks and indices.
- `ExcursionSpikes.consecutive_chain` requires a source-selected observation
  of `consecutive w` or `w.IsChain` for every `w : List Nat`, with an exact
  equivalence bridge to the original biconditional. The missing binding must
  establish actual positivity, rejected realization, whole-family sensitivity
  and observational dependence, accounting for empty and singleton words.

## Triage

The proof applies in every natural rank, including zero. Its count bound
is uniform and the induction uses reduced length within a fixed permutation
size. The result uses an exact fibre equivalence in the deletion case and
an endpoint argument in the exchanged-extremes case.

## ASSUMED-UNVERIFIED

Publication and freeze status are outside this local result.
