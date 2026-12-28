---
slug: hida-2026-additive-euclid-terminating-measure
bibkey: hida2026additive
doi: 10.5281/zenodo.24474166
url: https://math.colgate.edu/~integers/aag5/aag5.pdf
triage: theorem
motivation_gids:
  - D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure
---

# Hida's question on the measure of terminating positions

## Problem

Takanori Hida, *An Additive Variant of the Game Euclid*, *Integers* **26**
(2026), G5, §4, p. 19, asks, “Is the set \(E\setminus\mathbb Q^2\) measurable
and of positive measure?” [Published question](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=19) · [Library note](../Library/Analysis/hida2026additive.md).

| Source clause | Lean counterpart |
| --- | --- |
| All starts with \(0\le y\le x<1\) | `positionDomain` includes the diagonal and terminal edge. |
| Termination under every whole legal play | \(T(x,y)=(y,x+\lceil(1-x)/y\rceil y-1)\) for \(y>0\), as in Theorem 3's proof. `groupedStep` fixes \(y=0\). `terminatingPositions` restricts the start to the domain and tests the second coordinate after any natural number of iterates, including zero. |
| Remove \(\mathbb Q^2\) | `irrationalTerminatingPositions` removes `rationalPlane`, the joint image of rational pairs in the real plane. |
| Measurable and of positive measure | `claim` states null measurability for planar `volume` and strict positivity for its completion. |
| Exact conclusions | `measurable_and_zero` pairs completed measurability and zero completed volume. `result` uses zero volume to refute the affirmative proposition. |

## Motivation

The real game can continue indefinitely, so the planar size of the set where
every play terminates is a distinct question from the length of finite games.
An uncountable set can still have zero planar measure.

## Gap

Theorem 3(i) gives a rational-line incidence for nonterminal points in the
target set. The question of its measure is posed explicitly on p. 19. The
bounded source review found no earlier publication settling that question
and identified the general null-line and countable-union tools.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/47797) ·
[Independent review](https://github.com/the-omega-institute/trureturing/issues/47797#issuecomment-8150392274).

## Route

For \(y>0\), put \(a=\lceil(1-x)/y\rceil\). Before a wrap, a cumulative
multiplier \(s<a\) leaves exactly \(a-s\) as the new ceiling. Each unwrapped
move increases \(s\), and wrapping at the remaining ceiling reaches the
same \(T(x,y)\) within at most \(a\) moves. Iterating this observation shows
that reaching zero forces every maximal play to terminate. Choosing to wrap
on every turn gives an infinite legal play whenever the grouped orbit never
reaches zero. This identification comes from Hida's proof of Theorem 3,
pp. 14–15. Lean formalizes the grouped orbit, including zero iterations.
[Theorem 3 and its proof](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=14).

A terminating orbit yields a finite word of positive integers, empty when
the start is terminal. The second coordinate after following a word has
integer affine coefficients \((u,v,c)\), with \(u\ge0\) and \(v>0\).
Prepending \(k\) changes \((u,v,c)\) to \((v,u+kv,c-v)\) starting from
\((0,1,0)\). Each terminal word therefore places its start on the line
\(ux+vy+c=0\). A line has singleton vertical sections. Product volume
vanishes on each line and on their countable union, so even the full set
\(E\) is contained in a null set. Completion gives both requested conclusions.

## Falsifier

A disagreement with the grouped criterion would require a legal play that
avoids its next wrap indefinitely despite the positive increments of \(s\),
or a finite grouped orbit whose wrapping move is illegal. A failure of the
line-cover proof would require a terminal word outside its affine zero set
or a positive vertical section measure. The empty word checks the terminal edge.

## Evidence

The independent source and mathematical review verifies the legal-play
identification, the exact rational-pair exclusion and the branch-word proof.
The [Lean source](../D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.lean) proves completed measurability and zero
completed volume for the grouped-orbit set in the private theorem
`measurable_and_zero`. The public `result : ¬ claim` refutes strict
positivity. The proof derives incidence from the digit word and uses pinned Mathlib
`Measure.measure_prod_null_of_ae_null`, `measure_iUnion_null`,
`NullMeasurableSet.of_null` and `Measure.completion_apply`.
[Independent review](https://github.com/the-omega-institute/trureturing/issues/47797#issuecomment-8150392274).

- **Source.** SHA-256
  `100c05591fb482804d1a5b1964b8fba4f19656ee8aaef7329d032812d75d0471`.
- **Checks.** Scoped `make lean`, `make lean-report-prepare`, and
  `make lean-report-scoped`, each with
  `LEAN_TARGETS=D5.S3.Analysis.MeasureTheory.HidaTerminatingMeasure`,
  exited 0. The deposit used the same report, with SHA-256
  `184d5cc470c34e9789ff39592fdb55ad15f7e03396426e71e7a9d5b62625555e`.
  It records 42 declaration rows and confirms that `result` is the
  closed negation of `claim`.
  [Compiled evidence](https://github.com/the-omega-institute/trureturing/issues/47797#issuecomment-8164013968).
- **Axioms.** The report lists only `Classical.choice`, `Quot.sound`,
  and `propext` across the module, with all three in the closures of
  `claim`, `result`, and `measurable_and_zero`.
- **Freeze.** The registered deposit added the
  [frozen module state](../Golden/Frozen/state/D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.lean.json).
  Its 32 declaration entries match the report's included declarations,
  including the theorem `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.result`.
  The module statement ID is
  `sha256:2448959b6cb92ea2515474adc0718d82fee6e7a1d2c80651674c174a8ad1d306`.
  The report gives `result` statement ID
  `sha256:4b2a947deb68f47c8074f6b35f05434c125a684a9d82b571d830f5b8ffcf6cc9`.

## Triage

- **Refuted.** The compiled proof covers the grouped terminating set by
  countably many planar null lines. Via Hida's identification, the author's
  subset is Lebesgue measurable and null, so the positive-measure clause is false.
- **Related questions.** Relative density and infinite-digit realization are
  addressed separately. [Issue #47804](https://github.com/the-omega-institute/trureturing/issues/47804) ·
  [Issue #47795](https://github.com/the-omega-institute/trureturing/issues/47795).

## ASSUMED-UNVERIFIED

The bounded literature screen leaves later-work coverage incomplete. OpenAlex
rate-limited the query, and the Semantic Scholar and zbMATH readings were
incomplete.
