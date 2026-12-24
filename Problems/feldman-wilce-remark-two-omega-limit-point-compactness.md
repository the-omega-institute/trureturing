---
slug: feldman-wilce-remark-two-omega-limit-point-compactness
bibkey: feldmanwilce2026compactnesscliques
doi: 10.48550/arXiv.2608.13320
url: https://arxiv.org/abs/2608.13320
triage: theorem
motivation_gids:
  - D5/S3/Topology/StoneCech/SectionClosedGraph.exists_countablyCompact_closed_fibreGraph
---

# Does the finite clique property imply ω-limit-point compactness?

## Problem

David V. Feldman and Alexander Wilce, *A Note on Compactness and Clique Size*,
arXiv:2608.13320v1, §1, Remark 2, printed p. 5, give the first question as follows.

> However, we do not know whether, in the general, non-$T_1$ setting, $\omega$-lp compactness is necessary for finite cliques.

The authors' companion states this as `OmegaLimitPointCompactNecessaryQuestion`.
It quantifies over every carrier and every topology on it, with no separation
hypothesis. [Published Remark 2](https://arxiv.org/html/2608.13320v1#Thmremark2) · [Companion statement](https://github.com/DavidVFeldman/compactness-clique-size/blob/1f4da701cfb6d7588a90f005fa83698e3a1b081b/RequestProject/Chromatic.lean#L107-L112)

The preregistration records this first question and the proposed lower-set
topology witness. [Issue #44555](https://github.com/the-omega-institute/trureturing/issues/44555)

## Motivation

Lemma 2 gives the finite clique property from $\omega$-limit-point compactness
for arbitrary spaces and gives the converse under $T_1$. The existing
countably compact closed fibre-graph construction addresses arbitrary clique
sizes for one relation in the separate existence question. The necessity
question asks what the finite clique property forces in an arbitrary topology.
[Paper, Lemma 2 and Remark 2](https://arxiv.org/html/2608.13320v1#Thmlemma2)

## Gap

The hypothesis quantifies over every symmetric irreflexive binary relation
closed in all of $X\times X$, and over every subset whose distinct pairs
are related. The conclusion quantifies over every infinite subset $A$ of
$X$ and requires a point $x$ of $X$ such that $U\cap A$ is infinite for
every neighborhood $U$ of $x$.

The Lean formalization preserves the universe-polymorphic implication
`OmegaLimitPointCompactNecessaryQuestion`. Its exact refutation
`not_finiteCliqueProperty_imp_omegaLimitPointCompact` has type
`¬ OmegaLimitPointCompactNecessaryQuestion.{0}`. The witness lies in
`Type 0` and is $T_0$ and non-$T_1$.

## Route

Use Mathlib's lower-set topology on the natural numbers. The open initial
segment $[0,n]$ is finite and contains $n$. The whole carrier is infinite
and this neighborhood excludes each $n$ as an $\omega$-limit point of it.
Distinct natural numbers are distinguished by the initial segment of the
smaller number. The distinct points $0$ and $1$ have $0$ specializing to
$1$, which rules out $T_1$.

For a pair $(i,j)$ in a closed relation, put $k=\max(i,j)$. Both coordinates
specialize to $k$, so $(k,k)$ belongs to the product closure of the singleton
$\{(i,j)\}$. The closed relation contains that closure. Irreflexivity
excludes $(k,k)$, forcing the relation to be empty. Any infinite clique would
contain two distinct points in the relation, so every clique is finite.

## Falsifier

A pair in a whole-product closed irreflexive relation on this topology,
or an $\omega$-limit point of the infinite whole carrier, would falsify the
construction. Reversing specialization, using closedness only in the
complement of the diagonal, or replacing infinite neighborhood intersections
with nonempty ones would invalidate the correspondence to the published
question.

## Evidence

The D5 theorem `not_finiteCliqueProperty_imp_omegaLimitPointCompact` and
the lemmas establishing the $T_0$, non-$T_1$ witness depend on exactly
`propext`, `Classical.choice`, and `Quot.sound`. The canonical scoped
Lean report, blueprint emission, and the refutation's first freeze all
completed through `make` with exit code 0.
[Lean source](../D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.lean#L135) · [Emitted blueprint](../Blueprint/D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.md) · [Freeze record](../Golden/Frozen/state/D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.lean.json)

The inspector accepted the source-bound Reg registration for the exact topology readout with `source-equivalence` and status `declared_validated`, the repository-scoped Reg report and re-freeze passed, and CI remains pending.

The inspected paper and pinned authors' companion state the necessity
question as unresolved. The bounded checks recorded in issue #44555 did
not locate an earlier answer. [Authors' open list](https://github.com/DavidVFeldman/compactness-clique-size/blob/1f4da701cfb6d7588a90f005fa83698e3a1b081b/README.md#L52-L58) · [Issue #44555](https://github.com/the-omega-institute/trureturing/issues/44555)

## Triage

The formalization addresses a named published question under
`admission_basis: open-problem-resolution` with one public result and its
definitions and local proof helpers. The result's proof shape is `content`.
The diagonal at the maximum is the live intermediate step from membership
in the relation to a contradiction. The open finite neighborhoods of the
infinite carrier supply the other branch of the counterexample. The proof
uses pinned Mathlib topology and set results without direct frozen D5
dependencies. The fixed witness motivates the `I` tag. The proof is
topological on the infinite carrier, so `utility: none` applies.

### What the settlement shows

The D5 theorem refutes the implication even among $T_0$ spaces. Full-product
closedness and the specialization order jointly force all the admissible
relations on this witness to be empty. The $T_1$ equivalence and the
sufficiency of $\omega$-limit-point compactness for arbitrary spaces remain
the conclusions of Lemma 2. The separate existence question has its own
countably compact witness route through the fibre-graph construction.
[Paper, Lemma 2](https://arxiv.org/html/2608.13320v1#Thmlemma2) · [Fibre-graph application](https://github.com/the-omega-institute/trureturing/pull/19906)

## ASSUMED-UNVERIFIED

The bounded literature check leaves worldwide priority and author acceptance
unverified. Integration review remains pending.
