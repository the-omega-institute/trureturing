---
slug: nathanson-2026-problem10-binary-fiber-minimum-supports
bibkey: nathanson2026sumintersections
doi: 10.48550/arXiv.2604.04781
url: https://arxiv.org/abs/2604.04781v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/GroupWords/NathansonProblem10.result
---

# Nathanson Problem 10: binary fibers and inclusion-minimal supports

## Problem

Melvyn B. Nathanson, *Problems and results on intersections of product sets and sumsets in semigroups*, arXiv:2604.04781v3, Section 3, p. 6, asks:

> Problem 10. Determine the semigroups $S$ such that
>
> (1) For all $h \ge h_0$, there exists $x \in S$ with $r_{S,h}(x) = \infty$, and
>
> (2) $H_{\mathbb N}^{*}(S) = \{\mathbb N\}$.

The same question is Problem 8 in v2. The source uses $\mathbb N=\{1,2,3,\ldots\}$, and $r_{S,h}(x)$ counts ordered representations with repetitions. [v3, p. 6](https://arxiv.org/pdf/2604.04781v3#page=6) · [v2](https://arxiv.org/abs/2604.04781v2)

### Source correspondence

| Source clause | Canonical counterpart |
| --- | --- |
| Arbitrary semigroup $S$ | `{S : Type*} [Semigroup S]`, with no identity, commutativity or countability assumption. |
| Positive length $h$ and threshold $h_0$ | Lean `n : ℕ`, `n₀ : ℕ`, with $h=n+1$ and $h_0=n_0+1$. |
| Ordered $h$-fold representations | `Rep univ n x` is the subtype of tuples `Fin (n+1) → S` with `orderedProd n v = x`. |
| $r_{S,h}(x)=\infty$ | `Infinite (Rep univ n x)`. |
| Positive sequence index $q$ | Lean `j : ℕ` corresponds to $q=j+1$. |
| Asymptotically strictly decreasing sequences | `ASD A` means `Antitone A ∧ {j \| A j ≠ A (j+1)}.Infinite`. |
| Product intersection set $H(A_q)$ | `spectrum A = {n \| hfold (⋂ j, A j) n = ⋂ j, hfold (A j) n}`. |
| $H_{\mathbb N}^{*}(S)=\{\mathbb N\}$ | `spectrumFamily S = {univ}`. Every ASD sequence has the full spectrum `univ`, and at least one ASD sequence exists. |

## Motivation

The two conditions in Problem 10 are characterized by the binary multiplication fibers and finite inclusion-minimal supports. The selected external resolution is `D5/S3/Combinatorics/GroupWords/NathansonProblem10.result`. [Issue #46391](https://github.com/the-omega-institute/trureturing/issues/46391)

## Gap

A finite support supplies only finitely many ordered representations at a fixed length, although infinitely many representations may have non-minimal supports that contain the same minimal support. The question requires a criterion that allows infinite representation fibers while preserving product membership through decreasing intersections, and guarantees that the family of ASD spectra is nonempty.

## Route

For $x\in S$ and $n\ge0$, `BinaryFiber x` consists of the ordered pairs $(a,b)$ with $ab=x$. Define `minimalSupports n x` as the family of finite inclusion-minimal $F\subseteq S$ such that $x\in F^{n+1}$. The theorem states

$$
\begin{aligned}
&\bigl(\exists n_0\;\forall n\ge n_0\;\exists x\in S,\ \operatorname{Infinite}(\operatorname{Rep}(\operatorname{univ},n,x))\bigr)\\
&\qquad\land\ \operatorname{spectrumFamily}(S)=\{\operatorname{univ}\}\\
&\quad\Longleftrightarrow\\
&\bigl(\exists x\in S,\ \operatorname{Infinite}(\operatorname{BinaryFiber}(x))\bigr)\\
&\qquad\land\ \forall n\;\forall x\in S,\ \operatorname{Finite}(\operatorname{minimalSupports}(n,x)).
\end{aligned}
$$

An infinite binary fiber is identified with the length-two representation fiber. Splitting off the first factor gives the successor representation equivalence. One infinite binary fiber pads on the left to an infinite representation fiber at every length $h\ge2$. Conversely, finiteness of every binary fiber would inductively make every representation fiber finite.

Every representation contains an inclusion-minimal finite support, whose cardinality is at most $n+1$. A finite family of inclusion-minimal supports allows one support to persist through any decreasing sequence of sets. An infinite family of uniformly bounded supports has a sunflower with common root $C$ and pairwise disjoint nonempty petals. The unions of successive tails of the sunflower are strictly decreasing and each still represents $x$ at length $n+1$. Their common intersection is $C$, which cannot represent $x$ at that length by inclusion-minimality. This produces a missing exponent.

An infinite binary fiber implies that $S$ is infinite. Tails of an injective natural-number embedding into $S$ form a strictly decreasing sequence. With finite inclusion-minimal support families, every ASD sequence has spectrum `univ`. The existence of the tail sequence gives the reverse inclusion in `spectrumFamily S = {univ}`.

## Falsifier

A semigroup satisfying both source conditions with an infinite inclusion-minimal support family at some length and target would contradict the sunflower construction. A semigroup satisfying the binary-fiber and finite-support criteria but failing either source condition would contradict the padding or intersection-preservation argument.

## Evidence

The mathematical source is `D5/S3/Combinatorics/GroupWords/NathansonProblem10.lean`, with matching Blueprint Scribe and the settling declaration `result`. The existing integrated build log records successful compilation of the Lean module and its Reg mirror. The Lean example uses the left-zero semigroup on the naturals, with $ab=a$. Every positive product is its first factor, the binary fiber over $0$ contains the distinct pairs $(0,b)$ for all natural $b$, and the only inclusion-minimal support for each target $x$ at every positive length is $\{x\}$. Every ASD sequence has full spectrum, so the family of spectra is the singleton `{univ}`.

## Triage

Theorem. The characterization covers both conditions of v3 Problem 10 (v2 Problem 8) for arbitrary semigroups and supplies one Proved resolution claim.

## ASSUMED-UNVERIFIED

Exhaustive literature completeness and worldwide priority remain ASSUMED-UNVERIFIED. The related arXiv:2604.18869v2 addresses questions numbered 10 and 11 in Nathanson v2. [Source note](../Library/ArithUnits/nathanson2026sumintersections.md) · [van Doorn–Monticone–Tang](https://arxiv.org/abs/2604.18869v2)
