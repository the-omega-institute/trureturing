---
slug: kriepke-2026-one-step-quasi-conservation
bibkey: kriepke2026onestep
doi: null
url: https://arxiv.org/pdf/2611.41513v1#page=47
triage: theorem
motivation_gids:
  - D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation
---

# Kriepke’s Open Problem 5.19

## Problem

Björn Kriepke, *Shift-invariant functions with the polynomial composition
property*, arXiv:2611.41513v1, prints the following on PDF page 47.

> Show that the following two statements are equivalent:
>
> (a) c is quasi-conserved with special index q.
>
> (b) c ∘ (id + c) = c + c⁽q⁾ ⊙ Sᑫc.

[Original PDF](https://arxiv.org/pdf/2611.41513v1#page=47) · [Versioned HTML, Open Problem 4.19](https://arxiv.org/html/2611.41513v1#S4.Thmtheorem19)

The support is finite and q ranges over every integer offset in it. The
landscape indicator tests the prescribed bits at offsets from each site.
Definition 3.1 requires nonconservation and forbids simultaneous matches at
support separations other than q. Definition 3.11 deletes the bit test at q.
The shift reads the match at site i + q. The update adds the match indicator
modulo two, and the correction term multiplies the shortened and shifted
indicators pointwise. Equality is on every bi-infinite binary configuration.
[Definition 2.8](https://arxiv.org/pdf/2611.41513v1#page=9) · [Definition 3.1](https://arxiv.org/pdf/2611.41513v1#page=17) · [Definition 3.11](https://arxiv.org/pdf/2611.41513v1#page=23)

## Motivation

Remark 5.18 asks whether the one-step equation forces quasi-conservation
for all landscapes. Section 5 develops its composition argument under
Assumption 5.1, which includes quasi-conservation. Taking nonconservation
as an ambient hypothesis restricts the converse tested by the printed
question. [Assumption 5.1](https://arxiv.org/pdf/2611.41513v1#page=39) · [Remark 5.18](https://arxiv.org/pdf/2611.41513v1#page=47)

## Gap

Kriepke already lists `01*01` as conserved in Table 1. The refutation
shows that this landscape satisfies the one-step equation with q = 2.
Lyu, Zheng, Yuan and Hu prove the related criterion with conservation
allowed. Their proof of necessity in Theorem 3.2 starts from the one-step
equation. Restricting a bi-infinite identity to sufficiently long periodic
configurations gives their finite identity, and the conflict criterion in
Theorem A.1 transfers necessity back to the integer carrier. Theorem A.1
also gives sufficiency through polynomial composition. This argument
applies in their class with disjoint nonempty sets of zero and one labels,
zero outside the support, and q in the one-label set.
[Table 1](https://arxiv.org/pdf/2611.41513v1#page=19) · [Theorem 3.2 and proof](https://arxiv.org/pdf/2609.31174v2#page=6) · [Theorem A.1](https://arxiv.org/pdf/2609.31174v2#page=21)

## Route

Use offsets −2, −1, 1 and 2 with labels 0, 1, 0 and 1. For each support
separation, the two copies impose opposite bits at a shared site.
A match therefore survives simultaneous flips at all matched sites.
An output match cannot have a flipped tested bit because the match
causing the flip also survives and would conflict with it. At q = 2 the
two correction factors impose opposite bits at i + 1. The correction
vanishes and the match indicator is preserved.

## Falsifier

The conserved landscape `01*01` at q = 2 satisfies (b) and fails (a).
It also meets the geometric scope of normalized, nondegenerate,
two-sided landscapes. Its support contains both signs and omits zero,
and the label at the positive special index is one.

## Evidence

The closed Lean definition `claim : Prop` quantifies over lists of
integer offsets, bit labels and every signed q in the list. Repeating
an offset has no effect on the match test. The theorem
`KriepkeOneStepRefutation.result : Not claim` proves the literal negation
using the conserved witness on the full bi-infinite carrier.
[Lean source](../D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.lean) · [Blueprint](../Blueprint/D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.md)

## Triage

- Refuted in Lean under Definition 3.1. The positive witness settles
  the universal claim over signed support indices.
- In the class treated by Lyu et al., the one-step criterion characterizes
  the inclusive overlap condition. Adding nonconservation to the scope
  gives the strict equivalence by Definition 3.1. This is a literature
  consequence. [Theorem 3.2](https://arxiv.org/pdf/2609.31174v2#page=6) · [Theorem A.1](https://arxiv.org/pdf/2609.31174v2#page=21)
- The refutation uses the conservation case. The exact strict equivalence
  with an ambient nonconservation hypothesis over arbitrary signed
  landscapes is outside this Lean result.

## ASSUMED-UNVERIFIED

The literature search for an explicit settlement of the literal question
is scoped to the preregistration and cited sources.
[Preregistration #39278](https://github.com/the-omega-institute/trureturing/issues/39278)
