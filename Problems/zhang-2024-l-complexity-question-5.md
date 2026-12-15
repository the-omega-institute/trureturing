---
slug: zhang-2024-l-complexity-question-5
bibkey: zhang2024lcomplexity
doi: 10.48550/arXiv.2411.19364
url: https://arxiv.org/abs/2411.19364v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Congruence/ZhangLComplexityEventualStability
---

# Zhang's Question 5 on replacing ones by twos

## Problem

Pengcheng Zhang poses Question 5 in *The 2-complexity of even positive
integers*, Integers 24 (2024), A109, printed page 11.

> Let n ∈ Z⁺ and let R be a most efficient representation of n in terms of 1’s that does not contain 1 + · · · + 1 with more than three 1’s. Let a(n, R) be the even number obtained by replacing all the 1’s in R with 2’s. Then, is it true that ‖a(n, R)‖₂ = ‖n‖₁? If not, can one say anything about pairs (n, R) satisfying or violating this?

The formal `claim` quantifies over every positive natural `n` and every
binary expression tree `e` with addition and multiplication. An admissible
tree evaluates to `n` at one, attains the unrestricted minimum leaf count
`complexity 1 n`, and has at most three literal one summands in each
additive block. Multiplication separates blocks, and grouping additions
within a block preserves its count. The replacement `a(n, R)` is
`value 2 e`, which evaluates the same tree at two. Its complexity
`complexity 2 (value 2 e)` is the unrestricted minimum over expressions
using twos.

[Published question](https://math.colgate.edu/~integers/y109/y109.pdf#page=11) · [arXiv v1](https://arxiv.org/pdf/2411.19364v1#page=11)

## Motivation

The frozen Question 3 module supplies the expression evaluation and least
leaf count used here. Question 3 concerns repeated multiplication by a
fixed base. Question 5 changes the base at every leaf of a fixed optimal
expression and asks whether the resulting expression is still optimal.

## Gap

The universal equality requires replacement to preserve optimality for
every admissible expression. The two witnesses at eleven show that the
outcome can depend on the expression at fixed `n`. The preregistration
records the checks of the two published locators, repository search by
arXiv ID and title, and the first page of a MathOverflow title query. That
scope yielded no prior settlement of Question 5. [Preregistration #44394](https://github.com/the-omega-institute/trureturing/issues/44394)

## Route

Enumerate values attainable with exactly `k` leaves. The one-leaf spectrum
contains the base. For larger trees, split the leaves between the two
children and take all sums and products of their attainable values.
Discard values above 74. Positive operands ensure that an addition or
multiplication with value at most 74 has both children within the cap.
The structural proof makes membership equivalent to the existence of an
expression within the cap at that leaf count. A hit at `k` and absence
at every smaller count certify the natural minimum.

Both displayed witnesses have eight leaves and satisfy the additive
restriction. Their replacement values have the exact minima below.

| Expression at eleven | Replacement value | Minimum number of twos |
| --- | ---: | ---: |
| `(1+1+1)(1+1+1)+(1+1)` | 40 | 6 |
| `(1+1)((1+1)(1+1)+1)+1` | 74 | 8 |

## Falsifier

A positive `n` with an admissible optimal expression whose replacement
has strictly smaller complexity falsifies the universal equality. The
first witness gives `6 < 8` at eleven. A shorter expression at any of the
three certified minima would contradict the corresponding exact claim.

## Evidence

`D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.lean` contains
`question5_refuted : ¬ claim` and `both_behaviors_at_eleven`. The latter
binds the two admissible expressions to their evaluated replacement
values and exact minima. Private proofs link the capped spectra to the
minimum leaf counts and normalize the witnesses.

The companion’s Reg source uses the enrolled dependent-family template
with the exact base-two complexity occurrence at the preserving witness.
The law preserves all companion clauses, a constant-zero intervention
violates the last equality, and the registered readout gives base-two
complexities 6 and 8 at replacement inputs 40 and 74, respectively.
The compiled source audit records the binding for
`both_behaviors_at_eleven` as `declared_validated`. [#44394](https://github.com/the-omega-institute/trureturing/issues/44394)

## Triage

The designated result refutes the universal equality. The companion
provides both behaviors at a single integer and answers the follow-up to
that extent. A classification of all satisfying or violating pairs remains
open here.

## ASSUMED-UNVERIFIED

Full forward-citation coverage and publication priority remain unverified.
