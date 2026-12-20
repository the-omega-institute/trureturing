---
slug: mane-2026-negative-index-fibonacci-strict-amplitude
bibkey: mane2026vanishing
doi: null
url: https://arxiv.org/abs/2507.11596v4
triage: theorem
motivation_gids:
  - D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.conjecture_6_6_upper_bound
---

# Mane’s Conjecture 8.8 on strict negative-index root amplitudes

## Problem

S. R. Mane’s *Identically vanishing k-generalized Fibonacci polynomials*,
arXiv:2507.11596v5, §8.5, Conjecture 8.8 opens with “The following remains an
open question. For fixed $k\ge3$ and $n<0$ and $r\in[1,k-1]$,” and displays
equation (8.13).

$$
\zeta_{n,k}<\frac qr\qquad(q>k+r+1).
$$

Here $q$ and $r$ are the quotient and remainder in $1-n=qk+r$. The
parenthetical condition is printed with a strict inequality. The front matter
uses the v4 URL of the source note `mane2026vanishing`. The conjecture
quoted here is located in the v5 body.
[Mane v5, Conjecture 8.8](https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8)

For $x\ne0$, the factorization
$\mathcal F_{n,k}(x)=x^{r_{n,k}}P_{n,k}(x^k)$ identifies the source
equation $P_{n,k}(x^k)=0$ with the root equation for $\mathcal F_{n,k}$.
The statistic $\zeta_{n,k}$ is the maximum of $|x|^k$ over the nonzero
complex roots of a nonzero polynomial, with value zero for the zero
polynomial or an empty nonzero-root set.
[Mane v5, (5.1)](https://arxiv.org/html/2507.11596v5#S5.E1) · [Mane v5, §6](https://arxiv.org/html/2507.11596v5#S6)

## Motivation

For positive $r$, the floor $\lfloor |n|/k\rfloor$ in the upper-bound
clause of Conjecture 6.6 is $q$, since $|n|=qk+r-1$ and $1\le r<k$.
Conjecture 8.8 asks for the stronger bound $\zeta_{n,k}<q/r$ throughout
its specified range. The reciprocal root equation used for the floor
bound also gives the starting point for issue #43498.

## Gap

Proposition 8.7 gives explicit polynomials for $1+r\le q\le k+r$ and
for $q=k+r+1$. Equation (8.13) asks for a uniform strict bound throughout
the greater-quotient range $q>k+r+1$ and $1\le r<k$. In the reciprocal
variable, strictness requires excluding a zero on the boundary
$|z|=r/q$ as well as in the interior.
[Mane v5, Proposition 8.7](https://arxiv.org/html/2507.11596v5#S8.Thmtheorem7)

## Route

In Lean, `F k n` is the integer polynomial `a k (1-n).toNat`,
where $a_k(m)=\mathcal F_{1-m,k}$. Thus $n=1-qk-r$ gives the coefficient
index $qk+r$. For a nonzero complex root $x$ with $x^k\ne-1$, the
reciprocal root identity gives a zero of the normalized finite sum
at $z=-1/x^k$.

Put $R=r/q$ and $z=Ru$, and let $S$ contain the positive indices
$i<q$ with $r+ki\le q-i$. For $i\in S$, write $p_i=ki$ and $m_i=p_i+i$.
The index-zero term is $z-R$. After dividing the whole sum by $R$,
the index-zero term is $u-1$ and the other terms are
$\bigl(A_i(u-1)-B_i\bigr)g_i(u)$, where

$$
A_i=\frac{\binom{q-i}{r+p_i}}{\binom qr}
     \frac{R^{p_i}}{(1-R)^{m_i}},\qquad
b_i=\frac{r+p_i}{(q-i)R},\qquad
B_i=A_i(b_i-1),\qquad
g_i(u)=u^{p_i}\left(\frac{1-R}{1-Ru}\right)^{m_i}.
$$

Take one divided difference at $u=1$, writing
$g_i(u)=1+(u-1)h_i(u)$. Finite geometric sums give the same identity
at $u=1$ and give the bounds $|g_i(u)|\le1$ and
$|h_i(u)|\le M_i=p_i+m_iR/(1-R)$ throughout $|u|\le1$.
The binomial coefficient estimate gives

$$
A_i+B_i M_i\le
L_i=\frac{r!\,r^{p_i}}{(r+p_i)!}\left(1+\frac{p_i^2}{r}\right).
$$

For $k=3$, $L_1\le11/15$ and successive ratios are at most $2/21$.
For $k\ge4$, the respective bounds are $171/280$ and $1/8$.
Summing the geometric majorants gives $\sum_{i\in S}L_i\le77/95$ in
both cases.

Every active $A_i$ is positive because its binomial coefficient is
positive. Also $(q-i)R\le qR=r<r+p_i$, which gives $b_i>1$ and hence
$B_i>0$. The printed guard makes $i=1$ active, so $\sum_{i\in S}B_i>0$.
Substituting the divided difference, a zero would satisfy

$$
(u-1)G(u)=\sum_{i\in S}B_i,\qquad
G(u)=1+\sum_{i\in S}\bigl(A_i g_i(u)-B_i h_i(u)\bigr).
$$

On the closed unit disk, $|G(u)-1|\le77/95<1$, so $G(u)$ and its
inverse have positive real part. A zero would force $\operatorname{Re}u>1$,
which is impossible on that disk. Thus the reciprocal sum has no zero
on $|z|\le r/q$.

Since $|z|=1/|x|^k$, each nonzero root covered by the reciprocal equation
has $|x|^k<q/r$. Roots with $x^k=-1$ have $|x|^k=1<q/r$. For a nonzero
polynomial the nonzero-root amplitude set is finite, so its nonempty
supremum is attained at a root and retains the strict inequality.
The zero polynomial and the empty amplitude set both give amplitude
zero, which is strictly below the positive quotient.

## Falsifier

A nonzero complex root of a nonzero source polynomial with
$|x|^k\ge q/r$ under all the printed hypotheses would refute the bound.
An active coefficient exceeding its factorial majorant, a zero on the
closed reciprocal disk, or a discrepancy in the source index or
amplitude convention would invalidate the corresponding proof step.

## Evidence

The public endpoint is
`D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude.conjecture_8_8`.
Its signature is

```lean
theorem conjecture_8_8 {k q r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (hq : k + r + 1 < q) :
    amplitude k (F k (1 - (q : ℤ) * k - r)) < (q : ℝ) / r
```

The proof uses `eval_map_eq_zero_iff_reciprocalSum_eq_zero` and
`reciprocalSum_eq_affine_add_tail` from
`NegativeIndexFibonacciReciprocal` to transfer the root equation
and extract its index-zero term. It uses `amplitude` from
`NegativeIndexFibonacciAmplitudeBound` to encode the source convention.
[Endpoint Blueprint](../Blueprint/D5/S3/Zeros/NegativeIndexFibonacciStrictAmplitude.scribe.cs)

## Triage

The theorem addresses every triple in the strict positive-remainder
range of Conjecture 8.8. The $r=0$ branch mentioned after (8.13) and the
universal floor bound from Conjecture 6.6 are separate statements.
[Mane v5, Conjecture 8.8](https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8)

## ASSUMED-UNVERIFIED

Publication priority for the strict bound has not been verified.
