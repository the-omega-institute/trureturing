---
slug: agama-2018-power-sets-and-translates
bibkey: agama2020completesets
doi: 10.1007/s13226-020-0433-5
url: https://arxiv.org/abs/1802.05124v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Congruence/FiroozbakhtLeastSelfDivisorPowerMinusOne.firoozbakht_a092028
---

# Complete power sets and integer translates

## Problem

Theophilus Agama's *Complete Sets*, Definition 3.1 on printed p. 818,
calls a finite set of integers $A$ complete if $P(A)=bS(A)$ for some
integer $b$, where $P(A)$ and $S(A)$ are the product and sum of its
distinct elements. A set with sum zero is complete exactly when its
product is zero. [Journal, p. 818](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=2)

Both arXiv versions ask in Question 1 whether a complete power set exists.
The journal treats power sets over the natural numbers in Theorem 3.9 on
printed p. 822. The translate question is Question 2 in both preprints
and Question 1 on printed p. 824 of the journal. It asks whether a complete
$F$ has a complete translate $`F+\{s\}`$ for some integer $s<M$. All
three versions leave $M$ undefined and unquantified. The answers below
allow signed bases, signed set elements, and the shift $s=0$.
[ArXiv v1](https://arxiv.org/pdf/1802.05124v1#page=6) ·
[ArXiv v2](https://arxiv.org/pdf/1802.05124v2#page=6) ·
[Journal, p. 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6) ·
[Journal, p. 824](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=8) ·
[Library reference](../Library/Asymptotics/agama2020completesets.md)

## Motivation

The power-set question can be sharpened to a classification over all integer
bases. For the translate question, the exact cutoff decides every choice
of a common prescribed bound. The frozen Firoozbakht result gives a related
use of congruences and coprimality to control divisors of powers. Its setting is the least
$m>1$ dividing $n^m-1$ for natural $n>2$. [Firoozbakht divisor theorem](../D5/S3/Arith/Congruence/FiroozbakhtLeastSelfDivisorPowerMinusOne.lean)

## Gap

The zero-element construction supplies a complete translate without a
prescribed bound. Journal Question 1 leaves the bound $M$ free, so the
fixed-bound conclusion below states its quantifiers explicitly.

### Relation to prior results

Agama's Theorem 3.9 gives the negative answer for positive $r\ge2$ and
$n>1$. For $r=1$ the proof sums $n$ indexed copies of $1$. Under the
finite-set convention of Definition 3.1, the singleton $`\{1\}`$
has sum and product both equal to $1$ and is complete for every $n\ge1$.
The classification below also settles all negative bases. Its only
complete power set with more than one element is $`\{-2,4\}`$.
[Journal, Theorem 3.9, p. 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6)

Agama's Theorem 3.4 proves completeness of the normal form by using zero
among its elements. The translation step before rescaling already gives
an unbounded complete translate for any nonempty finite set, with
$s=-\min F$. Theorem 3.2(vi) already gives invariance under reflection.
The existential choice of a positive bound follows directly from the
completeness premise with $s=0$.
[Journal, Theorem 3.2, pp. 819–820](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=3) ·
[Journal, Theorem 3.4, p. 821](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=5)

The Nagell–Ljunggren equation concerns when the geometric quotient is a
perfect power for positive bases. The power-set proof here uses when that
quotient is a unit for signed bases.
[Bugeaud and Mihăilescu, §1](https://journals.msp.org/mscand/article/download/659/658)

For pairs, the earlier harmonic-mean factorization
$xy=b(x+y)\iff(x-b)(y-b)=b^2$ enumerates pairs for a fixed multiplier
$b$. In the translate calculation the difference $y-x=3$ is fixed and
the multiplier varies.
[Fixed harmonic mean calculation](https://math.stackexchange.com/a/1346515)

## Route

### ArXiv Question 1. Complete power sets

For every integer $r$ and integer $n\ge 1$, the set
$`A(r,n)=\{r^i : 1\le i\le n\}`$ is complete exactly when

$$
n=1,\qquad r=0,\qquad r=1,\qquad \text{or}\qquad (r,n)=(-2,2).
$$

Every singleton is complete with multiplier $1$. For $n\ge1$, the bases
$0$ and $1$ give the singletons $`\{0\}`$ and $`\{1\}`$. The base $-1$ gives
$`\{-1,1\}`$ when $n\ge2$, with sum zero and product $-1$. The set for $n=0$
is empty, with sum zero and product $1$, so it is incomplete. The same
holds for $n<0$ if the indexing convention is extended to those integers.

For $t=|r|\ge2$, the magnitudes $t^i$ strictly increase, so all powers in
the set are distinct. Put $E=n(n+1)/2$ and $G_n=1+r+\cdots+r^{n-1}$.
Then $S(A)=rG_n$ and $P(A)=r^E$. Cancelling the nonzero $r$ from
$r^E=b rG_n$ shows that completeness is equivalent to $G_n\mid r^{E-1}$.
Since $G_n\equiv 1\pmod r$, it is coprime to $r$. A divisor of a power of
$r$ that is coprime to $r$ is a unit, so completeness is equivalent to
$`G_n\in\{1,-1\}`$. [Euclid, *Elements*, VII.30](https://mathcs.clarku.edu/~djoyce/java/elements/bookVII/propVII30.html)

For $n=1$, $G_n=1$. For $n=2$, the only unit value of $1+r$ with
$|r|\ge2$ occurs at $r=-2$. In fact the set $`\{-2,4\}`$ has sum $2$ and
product $-8$, so the multiplier is $-4$. For $n\ge3$, the identity
$(r-1)G_n=r^n-1$ would force $r^n=r$ if $G_n=1$ and $r^n=2-r$ if
$G_n=-1$. In both cases the right-hand side has magnitude at most $t+2$,
while $|r^n|\ge t^3\ge 4t>t+2$. Thus $`\{-2,4\}`$ is the only
non-singleton complete power set.

### ArXiv Question 2 / journal Question 1. Complete translates below a bound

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

A complete power set outside the classification, or an incomplete set among
the listed cases, would disprove the power-set answer. A negative complete
shift of the reflected pair would contradict its shift list and would remove
that pair as the obstruction at the strict bound $M=0$. A positive prescribed
bound always admits the zero shift.

## Evidence

The original publication of the written proof remains pinned to its
commit. The current version is carried by the same pull request.
[Original written proof](https://github.com/the-omega-institute/trureturing/blob/12ede1e14c441cac92c96f399f073f71e073777d/src/number-theory/agama-complete-sets.md) ·
[Current pull request](https://github.com/the-omega-institute/trureturing/pull/37672)

The registered power-set classification and the registered six shifts for
$`\{3,6\}`$ each have a proof comment and an ordinary-JSON settlement in
#37655. The research reader exits 2 with `DUPLICATE_BLOCK` for `prereg`
because the issue contains both preregistration blocks. It emits no scored
readout for the issue.
[Question 1 registration](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7313580082) ·
[Question 1 proof](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7314254780) ·
[Question 1 settlement](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7314256120) ·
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

The signed-base classification and the uniform cutoff for prescribed
integer bounds are proved and kernel-checked in scratch Lean. ArXiv
Question 1 has the two-element witness $`\{-2,4\}`$. For journal Question 1
(arXiv Question 2), existentially choosing a bound gives $M=1$, while
requiring all prescribed bounds fails at $M=0$.

## ASSUMED-UNVERIFIED

Historical priority for the full signed-base classification and the sharp
cutoff for a prescribed translate bound remains unverified.
