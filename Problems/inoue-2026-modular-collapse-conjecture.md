---
slug: inoue-2026-modular-collapse-conjecture
bibkey: inoue2026haartype
doi: 10.48550/arXiv.2603.06174
url: https://arxiv.org/abs/2603.06174v2
triage: theorem
motivation_gids:
  - D5/S3/Zeros/GRH/Lib/General/Measure/HaarModulus
---

# Inoué’s Modular Collapse Conjecture

## Problem

In Conjecture 1, §11, p. 16, Inoué writes:

> Let $Q$ be a locally compact Hausdorff topological quasigroup satisfying
> the Moufang-type identity (N1). Assume that $Q$ admits a quasi-invariant
> measure with modular cocycle $j$. Then the cocycle collapses: $j \equiv 1$.

Definitions 1 and 2 require unique solvability of $ax=b$ and $ya=b$, with
continuous multiplication and both divisions. Identity (N1) is
$((xy)z)y=x(y(zy))$ for every $x,y,z$. Definition 4 requires a regular
Borel measure $\mu$ and $j(a)>0$ with $(L_a)_*\mu=j(a)\mu$ for every $a$,
where $L_a(x)=ax$. Definition 5 separately adds right-translation scaling.
[Quasigroups and topology](https://arxiv.org/pdf/2603.06174v2#page=4) ·
[Identity (N1)](https://arxiv.org/pdf/2603.06174v2#page=5) ·
[Definition 4](https://arxiv.org/pdf/2603.06174v2#page=7) ·
[Definition 5](https://arxiv.org/pdf/2603.06174v2#page=8) ·
[Conjecture 1](https://arxiv.org/pdf/2603.06174v2#page=16)

In `claim`, the carrier ranges over `Type` with a locally compact Hausdorff
topology and its Borel measurable space. The two inverse laws for each
continuous division express existence and uniqueness. The proposition
quantifies over the operation, regular measure and positive scalar function
and concludes `∀ a, j a = 1`. The witness in `Type` also disproves the
unrestricted mathematical assertion. The quantification is over the scalar
attached to the measure supplied in the antecedent.

## Motivation

The paper asks whether the quasigroup identity forces translation
invariance for a regular measure that is already scaled by each left
translation. The frozen `HaarModulus` module provides context for
pushforward identities under genuine invariance hypotheses. Classical left
Haar measure already satisfies left translation invariance by definition.
[Inoué, Remark 4](https://arxiv.org/pdf/2603.06174v2#page=8)

## Gap

A counterexample needs a locally compact Hausdorff topological quasigroup
obeying (N1), together with an actual regular Borel measure that has a
positive scalar at every left translation and a scalar different from one
at some translation. Discrete integer addition supplies all the algebraic
and topological conditions. The measure must realize the nontrivial scaling.

## Route

Inoué’s §9 gives the affine group and a left Haar measure $\lambda$ with
$(R_{(\alpha,\beta)})_*\lambda=\alpha\lambda$. The pushforward of $\lambda$
by group inversion is a nonzero regular Borel measure. Inversion sends
right translation by $g^{-1}$ to left translation by $g$, so the inverted
measure has left scalar $\alpha^{-1}$ at $g=(\alpha,\beta)$ and right
scalar one by left Haar invariance of $\lambda$. This gives a counterexample
at $g=(2,0)$ with $j(g)=1/2$. [Inoué, §9](https://arxiv.org/html/2603.06174v2#S9)

The Lean refutation uses a discrete abelian witness with equal left and
right scalars.

Take $Q=(\mathbb Z,+)$ with its discrete topology. Subtraction gives both
divisions and associativity gives (N1). Set
$\mu=\sum_{n\in\mathbb Z} 2^n\delta_n$. Its singleton masses are finite and
positive, with $\mu(\{0\})=1$. Singletons are neighborhoods, which gives
local finiteness. The space is σ-compact, so this locally finite measure is
regular by the pinned Mathlib regularity theorem for this space.

The inverse image of $\{b\}$ under $x\mapsto x+a$ is $\{b-a\}$. The mass
there is $2^{b-a}=2^{-a}2^b$. Equality on singletons gives equality of the
measures on the countable discrete space. Addition commutes, so the left
and right pushforwards both equal $2^{-a}\mu$. The scalar for $a=1$ is
$1/2$. The Lean proof uses the right calculation to supply the left law
in `claim`.

## Falsifier

The scaling direction can be checked at $a=b=1$. The translated mass at
$\{1\}$ comes from $\{0\}$ and equals one, while the original mass at
$\{1\}$ is two. A different scalar at that translation, a failure of
regularity or a mismatch in (N1) would invalidate the witness.

## Evidence

`D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.result` is the designated
negation of `claim`. The integer witness gives the `certified-instance`
utility with `refutes` as its basis. The proof uses pinned Mathlib for the
weighted Dirac sum, singleton extensionality, and regularity. There are no
direct frozen proof dependencies.
[Preregistration #44225](https://github.com/the-omega-institute/trureturing/issues/44225) ·
[Reading note](../Library/Analysis/inoue2026haartype.md)

## Triage

Tier 1. The published numbered conjecture has a concrete counterexample
with the admission basis `open-problem-resolution`. The content of the
proof is the construction of the measure and verification of its exact
scaling on the witness.

- The same witness also has both positive scaling functions in Definition
  5. Its cocycle is multiplicative by $2^{-(a+b)}=2^{-a}2^{-b}$, in agreement
  with the conclusion of Theorem 3. That conclusion permits the value
  $j(1)=1/2$. [Theorem 3](https://arxiv.org/pdf/2603.06174v2#page=17)
- Finite positive total mass would force the left scalar to be one by
  evaluating the pushforward law on the whole space and cancelling that
  mass. The displayed witness has infinite total mass, as its singleton
  masses are unbounded. This observation is a consequence of the defining
  equation and the witness masses.

## ASSUMED-UNVERIFIED

The limited external priority search leaves publication priority for the
discrete abelian witness unverified.
