---
slug: li-yuan-2026-ternary-cyclic-code-conjecture-4-2
bibkey: liyuan2026cycliccodes
doi: 10.48550/arXiv.2607.02239
url: https://arxiv.org/abs/2607.02239v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Coding/UniqueDecodingRadius
---

# Li–Yuan Conjecture 4.2

## Problem

Let $n>3$ be prime and $f=\operatorname{ord}_n(3)$ odd, with $r=(n-1)/f$.
Fix a primitive $n$th root $\zeta$ in $\mathbb F_{3^f}$. For a ternary cyclic
code $C$ whose DFT support is a union of $t$ distinct nonzero ternary cyclotomic
cosets, Conjecture 4.2 asserts that $C$ has no full-weight word if and only if
its DFT support excludes zero and $t\le r/2$.
[Pinned source, printed p. 20](https://arxiv.org/pdf/2607.02239v1#page=20)

| Source clause | Lean representation |
| --- | --- |
| Prime $n>3$, odd order $f$ | `[Fact n.Prime]`, `3 < n` and `Odd (orderOf (3 : ZMod n))`. |
| DFT over $\mathbb F_{3^f}$ | Every `ζ : FourierField n` with `IsPrimitiveRoot ζ n`, using positive exponents. |
| Ternary cyclic code | Every submodule of `ZMod n → ZMod 3` closed under cyclic shifts. |
| Code support | A frequency belongs if some word in the code has a nonzero DFT coefficient at that frequency. |
| Union of $t$ distinct nonzero cosets | Every finite family `B` satisfying `CosetFamily`, with the union equal to the code support and `t = B.card`. |
| No full-weight word | No word in $C$ is nonzero at every coordinate in `ZMod n`. |
| Biconditional | `claim` retains the exclusion of zero and the bound `B.card ≤ ((n - 1) / orderOf (3 : ZMod n)) / 2`. |

## Motivation

The repository's coding theory includes bounds on unique decoding in terms of
Hamming distance. This problem asks a separate Hamming-weight question about
cyclic codes, using the support of their Fourier transforms.
[Preregistration #37590](https://github.com/the-omega-institute/trureturing/issues/37590)

## Gap

The implication from the support condition to absence of a full-weight word
fails at prime length $431$.

## Route

Let $H=\langle3\rangle\subset(\mathbb Z/431\mathbb Z)^\times$. Take the word
$c_j=-1$ on $13H\cup31H\cup35H\cup47H$ and $c_j=1$ elsewhere. Its cyclic span
contains it and is a ternary cyclic code. The certificate verifies all 431
coefficients of the cyclic convolution of $c$ with the annihilator. Thus for
$P(X)=\sum_j c_jX^j$ the degree-215 annihilator $a$ satisfies
$X^{431}-1\mid Pa$, with $a(1)=2$.

A cyclic shift multiplies each DFT coefficient by a root power, so the support of
the whole span equals the nonvanishing evaluations of $P$ on the root powers.
For each supported frequency $k$, the annihilator vanishes at $\zeta^k$. It takes the nonzero value $2$ at $1$.
This gives at most 215 supported frequencies and excludes zero. Cubing acts as
multiplication by 3 on the frequency index. The nonzero cosets have size 43 and
there are ten, so at most five occur in the support. The generator has weight 431.

## Falsifier

A nonzero cyclic convolution coefficient, a zero coordinate of the generator,
or a mismatch between code support and polynomial evaluations would invalidate
the certificate route. The root existence, coset partition and counting bounds
are proof obligations in the Lean derivation.

## Evidence

The candidate exports `result : Not claim`. Its axiom closure is
`propext`, `Classical.choice` and `Quot.sound`.
[Lean](../D5/S3/Arith/Coding/LiYuanConjecture42Refutation.lean) ·
[Scribe](../Blueprint/D5/S3/Arith/Coding/LiYuanConjecture42Refutation.scribe.cs) ·
[Library note](../Library/Fourier/liyuan2026cycliccodes.md)

## Triage

The length-431 witness refutes Conjecture 4.2 in the pinned version. Conjecture
4.1 is a separate counting assertion.

## ASSUMED-UNVERIFIED

The literature search recorded by issue #37590 is bounded. Publication
priority and unpublished resolutions remain unverified.
