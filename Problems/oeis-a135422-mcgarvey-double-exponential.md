---
slug: oeis-a135422-mcgarvey-double-exponential
bibkey: mcgarvey2007a135422
doi: null
url: https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A135/A135422.seq
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Asymptotic/McGarveyA135422.result
---

# McGarvey's OEIS A135422 asymptotic conjecture

## Problem

Gerald McGarvey's conjecture and recurrence appear in the pinned OEIS A135422 record at Git OID `1adc65f9f1fda16f4c380b63a2d49e283518ee11`. The entry gives offset `1,3` and its PARI program starts at index 1. [Pinned OEIS record](https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A135/A135422.seq) · [Official revision history](https://oeis.org/history?seq=A135422)

> Conjecture: limit n->infinity Phi^(Phi^(n-c))/a(n) = 1 where c is a constant = 3.47348961175710091....

> a(1) = 1, a(n) = Sum(k=1,n-1, a(k)^F(n-k)) where F(m) is the m-th Fibonacci number.

Let $F_0=0$, $F_1=1$, and $F_{j+2}=F_j+F_{j+1}$. For $n\ge 2$ the recurrence defines
$a_n=\sum_{k=1}^{n-1}a_k^{F_{n-k}}$ with $a_1=1$.
Write $\varphi=(1+\sqrt5)/2$ and take natural logarithms. The exact shift and limit are
\[
c=4+\frac{\log(\sqrt5\log\varphi/\log 4)}{\log\varphi},
\qquad
\lim_{n\to\infty}\frac{\varphi^{\varphi^{n-c}}}{a_n}=1.
\]
Both powers and the division are real. The natural index is cast to a real before subtracting $c$.

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| $a_1=1$ and the recurrence on every $n\ge2$ | `sequence` uses the natural interval `Finset.Ico 1 n` and the exponent `Nat.fib (n - k)`. The positive-index recursion determines all positive terms independently of the auxiliary value at zero. |
| Phi and the shift represented by the decimal | `Real.goldenRatio` and `exponentShift : ℝ` are the exact real constants. |
| Limit of the double exponential divided by $a_n$ | `result` uses `Filter.Tendsto` along natural `atTop` to the real neighborhood filter at 1, with the denominator given by the real cast of `sequence n`. |

## Motivation

The equivalent identifies which summand controls a nonlinear recurrence whose number of terms grows with the index. The shift follows from the exact coefficient of $\varphi^{n-4}$ in Binet's formula.

## Gap

The bounded literature and repository searches in the preregistration found no prior resolution of this exact limit. The Fibonacci identities and Binet's formula supply ingredients. The moving range of indices in the recurrence requires a uniform estimate. [Preregistration #35628](https://github.com/the-omega-institute/trureturing/issues/35628)

## Route

Write $D_n=4^{F_{n-4}}$ for $n\ge4$. The summand at $k=4$ equals $D_n$. For $n\ge9$, the terms at $k=1,2$ equal one, and the terms at $k=3,5,6$ divided by $D_n$ are bounded by $2^{-F_{n-6}}$, $2^{-F_{n-8}}$ and $2^{-F_{n-9}}$, respectively. These bounds follow from the Fibonacci recurrence and the initial values $a_3=2$, $a_5=8$ and $a_6=18$.

For $7\le k<n$, put $p=k-4$ and $q=n-k$. The inductive bound $a_k\le4D_k$ bounds its summand by $2^{(2F_p+2)F_q}$. Fibonacci addition and monotonicity give
\[
2F_{p+q-4}+(2F_p+2)F_q\le 2F_{p+q}.
\]
Thus every such summand is at most $D_n 2^{-2F_{n-8}}$. The number $n-7$ of summands is at most $2^{F_{n-8}+1}$. Their total is at most $2D_n 2^{-F_{n-8}}$. This bound and the fixed summands close strong induction for $a_n\le4D_n$ starting at $n=7,8$. Summing the fixed and moving contributions then gives
\[
0\le\frac{a_n}{D_n}-1\le 7\,2^{-F_{n-9}}\qquad (n\ge9),
\]
so $a_n/D_n\to1$.

The shift gives $(\log\varphi)\varphi^{n-c}=(\log4)\varphi^{n-4}/\sqrt5$. Write $\psi=(1-\sqrt5)/2$. Binet's formula yields
\[
\frac{\varphi^{\varphi^{n-c}}}{D_n}=4^{\psi^{n-4}/\sqrt5}\qquad(n\ge4).
\]
Since $|\psi|<1$, this ratio tends to 1. Dividing by $a_n/D_n$ proves the stated limit.

## Falsifier

A proof that the exact quotient stays a positive distance from 1 along unbounded natural indices would refute the conjecture. A failure of the intermediate bound at any $n\ge9$ would refute that bound.

## Evidence

The frozen theorem is `D5/S1/Recurrence/Asymptotic/McGarveyA135422.result` on the official Mathlib backend. The matching Blueprint carries a typed `Proved` edge. The source-owned Reg registration validates the exact convergence predicate of the quotient with a source-equivalence bridge and an unknown continuation. The theorem's axiom closure consists of `propext`, `Classical.choice` and `Quot.sound`. [Lean source](../D5/S1/Recurrence/Asymptotic/McGarveyA135422.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/Asymptotic/McGarveyA135422.md) · [Reg](../Reg/D5/S1/Recurrence/Asymptotic/McGarveyA135422.lean)

## Triage

Tier 1 exact positive resolution of the published conjecture in [#35628](https://github.com/the-omega-institute/trureturing/issues/35628).

### What the settlement shows

- **Proved in Lean.** The original quotient tends to 1 for the exact real shift. The public declaration is `D5/S1/Recurrence/Asymptotic/McGarveyA135422.result`.
- **Proved in its Lean proof.** The private lemma `scaledError` bounds the relative error of the dominant summand by $7\,2^{-F_{n-9}}$ uniformly for $n\ge9$, in integer-scaled form. The private lemma `numeratorRatio` gives the exact Binet correction for every $n\ge4$.
- **Computed in exact rational arithmetic outside Lean.** The shift satisfies $3.4734896117571009139151623929<c<3.4734896117571009139151623931$. The bounds use integer-square-root enclosures and a 64-term logarithm expansion with an explicit tail bound. [Preregistered arithmetic method](https://github.com/the-omega-institute/trureturing/issues/35628)
- **Source scope.** The cited entry states the recurrence, its terms and the conjecture. The equivalent resolves the conjecture throughout that positive-index domain.
- **Open.** Sharpness of the uniform bound and the effect of changing the recurrence weights are outside the resolution.

## ASSUMED-UNVERIFIED

Worldwide literature completeness and publication priority remain unverified.
