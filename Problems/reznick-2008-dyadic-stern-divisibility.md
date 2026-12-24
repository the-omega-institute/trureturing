---
slug: reznick-2008-dyadic-stern-divisibility
bibkey: reznick2008stern
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL11/Reznick/reznick4.pdf
triage: theorem
motivation_gids:
  - D5/S3/PrimeForms/SternBrocot/AdamsonSternFareyInverse.stern
---

# Reznick's dyadic Stern divisibility conjecture

## Problem

For every natural exponent $r$, Reznick conjectures
$T(2^r;22,0)=T(2^r;27,0)$. Equation (11) defines $T(N;d,0)$ as
the number of natural indices $0 \le n<N$ satisfying $d \mid s(n)$.
The Stern sequence has $s(0)=0$ and $s(1)=1$, so both sides include the
index zero and both counts equal one for $r=0$.
[Journal article, §1 after (15)](https://cs.uwaterloo.ca/journals/JIS/VOL11/Reznick/reznick4.pdf#page=3)

## Motivation

The two moduli have the same limiting density of zero Stern residues.
The conjecture asks for exact equality at every dyadic cutoff.

## Gap

The journal reports agreement through $r=19$. Its closing remarks
describe recurrences for dyadic counts and discuss other modulus pairs.
The issue records the bounded prior-art search and the scope of its findings.
[Issue #46069](https://github.com/the-omega-institute/trureturing/issues/46069)

## Route

On the residues modulo $d$, let $A_d$ send an integer-valued function
to the sum of its evaluations at $(a,a+b)$ and $(a+b,b)$, with
addition modulo $d$. Let $f_d(a,b)$ be the indicator of $a=0$.
Splitting a dyadic range by parity identifies the exact count with
$(A_d^r f_d)(0,1 \bmod d)$.

For $d=22$ and $d=27$, evaluate $p(A_d)f_d$ on the states satisfying
$\gcd(a,b,d)=1$. The coefficients of $p$, in ascending degrees, are

```text
64, -96, 32, 16, -28, 30, -32, 27, -22, 15, -10, 7, -4, 1
```

The residual is zero on both primitive state sets. Both transitions
preserve primitivity, so applying $A_d$ repeatedly preserves this
identity. The two scalar sequences have identical initial values
$(1,1,1,1,1,1,1,1,5,13,29,53,105)$. The leading coefficient one
determines every later value from the preceding thirteen.

## Falsifier

Any natural $r$ with unequal divisibility counts would refute the claim.

## Evidence

The Lean declaration
`D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility.result`
counts indices by cardinality of the two filtered ranges. Its proof
uses the exact parity bridge, both bounded integer certificates and
strong induction on the exponent.

## Triage

### What the settlement shows

The all-exponent equality follows from a common monic annihilator and
matching seeds. The parity bridge applies to any positive modulus. The
extension argument also applies whenever an annihilator vanishes on a
transition-closed state set containing the initial state. The equality
proved here concerns the specified moduli at dyadic cutoffs. The
article's uniform-distribution arguments hold independently of it.

## ASSUMED-UNVERIFIED

The contents of the work listed as in preparation in reference [16] have
not been verified. The bounded literature search does not establish priority.
