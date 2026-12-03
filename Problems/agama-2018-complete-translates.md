---
slug: agama-2018-complete-translates
bibkey: agama2020completesets
doi: 10.1007/s13226-020-0433-5
url: https://arxiv.org/abs/1802.05124v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Congruence/FiroozbakhtLeastSelfDivisorPowerMinusOne.firoozbakht_a092028
---

# Complete translates below a bound

## Problem

Theophilus Agama's *Complete Sets*, Definition 3.1 on printed p. 818,
calls a finite set of integers $A$ complete if $P(A)=bS(A)$ for some
integer $b$, where $P(A)$ and $S(A)$ are the product and sum of its
distinct elements. A set with sum zero is complete exactly when its
product is zero. [Journal, p. 818](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=2)

This dossier anchors Question 2 of both arXiv editions, which is
Question 1 on printed p. 824 of the journal. It asks whether a complete
set $F$ has a complete translate $`F+\{s\}`$ for some integer $s<M$.
All three versions leave $M$ undefined and unquantified. The shift $s=0$
is permitted whenever $M>0$.
[arXiv v1](https://arxiv.org/pdf/1802.05124v1#page=6) · [arXiv v2](https://arxiv.org/pdf/1802.05124v2#page=6) ·
[Journal, Question 1, p. 824](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=8) ·
[Library reference](../Library/Asymptotics/agama2020completesets.md)

## Motivation

A cutoff for a common prescribed bound distinguishes the universal and
existential readings of the question. The frozen Firoozbakht result
illustrates how congruences restrict an integer divisor in a different
setting. Here the sum of the translated pair is always odd, which lets
us remove a factor of four from the divisibility test.
[Firoozbakht divisor theorem](../D5/S3/Arith/Congruence/FiroozbakhtLeastSelfDivisorPowerMinusOne.lean)

## Gap

The zero-element construction supplies a complete translate without a
prescribed bound. The printed question leaves $M$ free, so the
fixed-bound conclusion states its quantifiers explicitly.

Agama's Theorem 3.4 proves completeness of the normal form by using zero
among its elements. The translation step before rescaling already gives
an unbounded complete translate for any nonempty finite set, with
$s=-\min F$. Theorem 3.2(vi) already gives invariance under reflection.
The existential choice of a positive bound follows directly from the
completeness premise with $s=0$.
[Journal, Theorem 3.2, pp. 819–820](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=3) ·
[Journal, Theorem 3.4, p. 821](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=5)

For pairs, the earlier harmonic-mean factorization
$xy=b(x+y)\iff(x-b)(y-b)=b^2$ enumerates pairs for a fixed multiplier
$b$. In the translate calculation the difference $y-x=3$ is fixed and
the multiplier varies.
[Fixed harmonic mean calculation](https://math.stackexchange.com/a/1346515)

## Route

For any prescribed integer $M$, **every finite complete integer set has a
complete integer translate with $s<M$ exactly when $M>0$**. The same
cutoff applies if $M$ is a real threshold. The shift itself is always
integer.

Take $`F=\{3,6\}`$, which is complete since $18=2\cdot9$. Translation is
injective, so $`F+\{s\}=\{s+3,s+6\}`$ has two elements for every integer
$s$. Its sum $d=2s+9$ and product $p=(s+3)(s+6)$ satisfy

$$
4p=d^2-9.
$$

If $d\mid p$, the identity gives $d\mid9$. Conversely, if $d\mid9$, then
$d\mid4p$, and $\gcd(d,4)=1$ since $d$ is odd. Thus $d\mid p$ exactly
when $d\mid9$. The signed divisors of $9$ give the following complete list
via $s=(d-9)/2$.

| Shift $s$ | Sum $d$ | Product $p$ | Multiplier $p/d$ |
| ---: | ---: | ---: | ---: |
| $-9$ | $-9$ | $18$ | $-2$ |
| $-6$ | $-3$ | $0$ | $0$ |
| $-5$ | $-1$ | $-2$ | $2$ |
| $-4$ | $1$ | $-2$ | $-2$ |
| $-3$ | $3$ | $0$ | $0$ |
| $0$ | $9$ | $18$ | $2$ |

For this $F$, a shift below $M$ exists exactly when $M>-9$. In particular,
the strict bound $M=-9$ gives a counterexample to the assertion with
arbitrary prescribed bounds.

For $`-F=\{-3,-6\}`$, the translated set $`(-F)+\{s\}`$ is the negation of
$`F+\{-s\}`$. Negation changes the sign of the sum and preserves the product
of a pair. Consequently the complete shifts for $-F$ are
$0,3,4,5,6,9$. The pair $-F$ is itself complete and has no complete
shift below any $M\le0$. For $M>0$, $s=0$ works for every complete $F$.
This proves the uniform cutoff.

- **Arbitrary prescribed bound.** The universal assertion over all
  complete $F$ and all bounds is false, by $`F=\{3,6\}`$ at $M=-9$.
- **Existentially chosen bound.** The assertion is true even with one
  common choice $M=1$ for all complete $F$, using $s=0$.
- **Bound prescribed as a function of $F$.** The answer depends on the
  function. For any nonempty $F$, taking $s=-\max F$ puts zero in the
  translate. Thus $M(F)>-\max F$ suffices, and $M(F)=1-\max F$ is one
  choice that works for every nonempty $F$. A prescribed function with
  $`M(\{3,6\})\le-9`$ fails on $`\{3,6\}`$.

## Falsifier

A negative complete shift of the reflected pair would contradict its shift
list and remove that pair as the obstruction at $M=0$. A positive
prescribed bound always admits the zero shift.

## Evidence

The paired registrations in #37655 produce `DUPLICATE_BLOCK` for `prereg`
in the research readout.
[Original written proof](https://github.com/the-omega-institute/trureturing/blob/12ede1e14c441cac92c96f399f073f71e073777d/src/number-theory/agama-complete-sets.md) ·
[Question 2 registration](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7313580930) ·
[Question 2 proof](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7314258694) ·
[Question 2 settlement](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7314260190)

### Verification

Lean 4.35.0 checked the two scoped scratch proofs and the seven independent
review statements against Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
A separate two-thread scratch check of `Agama5.Translates` and
`Agama5.UniformBound` exited 0 with warnings treated as errors. It checked
`Agama5.complete_translate_neg_three_neg_six_iff` and
`Agama5.uniform_shift_bound`. The source SHA-256 digests for the two modules are
`c24c5ea61bad1231d1b6a51e99f23e5b0df89b782fb32b2dbf7f22634f9a03e1` and
`babc7664df8261bb816ef06281230b25a3fd136c57fec4b0b8838d559f593436`.
For a prescribed integer $M$, `Agama5.uniform_shift_bound` states that every
complete `Finset ℤ` admits an integer $s<M$ with $`F+\{s\}`$ complete if and
only if $0<M$. Completeness means integer sum divides integer product. The check also
verified failure at $M=0$ and success at $M=1$. The inspected axiom closures
use `propext`, `Classical.choice`, and `Quot.sound`. These are scoped scratch
checks. The real-threshold statement is supported by the written argument.

## Triage

The cutoff for prescribed integer bounds is proved and kernel-checked in
scratch Lean. The written proof covers real bounds. Existentially choosing
a common bound gives $M=1$. Requiring all prescribed bounds fails at $M=0$.

## ASSUMED-UNVERIFIED

Historical priority for the sharp cutoff remains unverified.
