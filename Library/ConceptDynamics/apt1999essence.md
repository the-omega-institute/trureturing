---
bibkey: apt1999essence
authors: Krzysztof R. Apt
year: 1999
title: The Essence of Constraint Propagation
doi: "10.1016/S0304-3975(99)00032-8"
url: https://ir.cwi.nl/pub/17342/17342A.pdf
claim: "Section 2.1, Theorem 7 and Corollary 8 give the common limit of fair inflationary monotone iteration and its stabilized least fixed point."
strata_touched:
  - D5/S1/FixedPoints/FairPruningStabilization
license: citation-only
triage: anchor
---

# The Essence of Constraint Propagation

Krzysztof R. Apt, *Theoretical Computer Science* 221 (1999), 179–210.

## Verified locator

Section 2.1, “Chaotic iterations on simple domains,” contains Theorem 7
(Chaotic Iteration, printed pp. 184–185) and Corollary 8 (Stabilization,
printed p. 185). Theorem 7 identifies the limit of any fair run of finitely
many inflationary monotone functions with the limit of iterating their
pointwise join from the least element. Corollary 8 gives stabilization at
the least fixed point of the join under the finite-chain condition.
[Journal DOI](https://doi.org/10.1016/S0304-3975(99)00032-8).
[Institutional copy](https://ir.cwi.nl/pub/17342/17342A.pdf).
[Issue #42168 Verified locators](https://github.com/the-omega-institute/trureturing/issues/42168#verified-locators).

For finite deletion rules, use the subsets of the given initial set ordered
by reverse inclusion. The initial set is the least element, every update
is inflationary in this order, and the join of rule outputs is their
intersection. Deflation implies that a fixed point of this intersection is
fixed by every rule. Thus the stabilized least fixed point in Apt's order
is the greatest common fixed subset in inclusion order. The exact bounded
call counts and schedules attaining them extend Quantum Geometry §24.1.
