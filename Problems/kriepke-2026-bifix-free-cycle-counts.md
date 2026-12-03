---
slug: kriepke-2026-bifix-free-cycle-counts
bibkey: kriepke2026shift
doi: 10.48550/arXiv.2611.41513
url: https://arxiv.org/pdf/2611.41513v1#page=87
triage: theorem
motivation_gids:
  - D5/S1/Dynamics/PeriodicOrbits/OrbitCounting
---

# Kriepke Conjecture 7.28

## Problem

Björn Kriepke, *Shift-invariant functions with the polynomial composition property*,
arXiv:2611.41513v1, Conjecture 7.28, printed and PDF page 87:

> The cycle structure of id + ∗a₁ . . . aₘ is identical to the cycle structure
> of χ⁽ᵐ⁾ for any bifix-free string a₁ . . . aₘ.

For every positive cyclic dimension n, length m ≥ 2, and bifix-free binary
word w of length m, update site s by adding the occurrence indicator
of w at sites s+1, …, s+m modulo n, with addition modulo 2. For every positive d,
compare the number of distinct directed cycles of length d against the same
update for $0^{m-1}1$. Rotating the starting point along one cycle preserves its identity.
The versioned HTML renders the same claim as Conjecture 6.28. [Pinned PDF](https://arxiv.org/pdf/2611.41513v1#page=87)

## Motivation

For distinct bifix-free words of the same length m with 2 ≤ m < n,
Zhao–Tang–Wang’s Theorem 10 gives an abstract isomorphism of the composition
monoids, leaving the distribution of orbit lengths as a counting question.
The claim includes dimensions divisible by m, where a finite functional graph
has transient states as well as cycles. [Theorem 10](https://opencryptology.org/2026/1249.pdf#page=12)

## Gap

Zhao–Tang–Wang count fixed points for one mask in the range 2 ≤ m < n with m ∤ n and
propose higher-mask counting. Kriepke and Lyu–Zheng–Yuan–Hu supply the composition
and iteration identities. The joint count for mixed masks and its transfer to
parity conditions for every iterate establish the stated equality. The scope
of the literature comparison is given in the preregistration. [Issue #37513](https://github.com/the-omega-institute/trureturing/issues/37513)

## Route

Complementation conjugates the update to the update for the complemented word
and preserves bifix-freeness. Two constrained offsets that map to the same
cyclic site must have the same residue modulo the word length whenever their
masks coexist. This covers all wraps and includes two offsets of one mask.
If this compatibility holds everywhere, all bits outside the union of
constrained sites are free, yielding the exact joint count.

Inclusion–exclusion gives the count of every exact occurrence profile.
The one-step identity for the higher masks and Pascal’s rule express each
iterate using binomial parity. Summing the profile counts over the profiles
with even parity at every site gives equality of the fixed-point counts.
The existing OrbitCounting lemmas convert these counts to equality of literal
cycle counts. The result is uniform in all parameters, with utility classified
as `none`.

## Falsifier

A positive cyclic dimension and a bifix-free word of length at least two
with a different number of d-cycles from the reference word, for any
positive d, would refute the conjecture.

## Evidence

The Lean declaration `Kriepke.fixed_count_eq` compares the fixed-point counts
of the actual finite maps. The declaration `Kriepke.result` compares the
cardinalities of the actual orbit types through the existing OrbitCounting
lemmas. Both use only `propext`, `Classical.choice`, and `Quot.sound`.
[Typed Blueprint](../Blueprint/D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.md)

## Triage

Tier 1 published conjecture with a pre-implementation statement and source
audit at [issue #37513](https://github.com/the-omega-institute/trureturing/issues/37513).

## ASSUMED-UNVERIFIED

The literature comparison covers the sources listed in the preregistration.
Priority beyond those sources is unverified.
