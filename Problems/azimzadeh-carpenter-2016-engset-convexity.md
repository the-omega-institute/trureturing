---
slug: azimzadeh-carpenter-2016-engset-convexity
bibkey: azimzadehcarpenter2016engset
doi: 10.1016/j.orl.2016.02.011
url: https://arxiv.org/abs/1511.00291v5
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Engset/Conjecture8.conjecture8
---

# Azimzadeh–Carpenter Engset Conjecture 8

## Problem

Section 6, PDF p. 6 of *Fast Engset computation* states:

> Conjecture 8. f is convex on [0, ∞).

For integers $0<m<N$ and real $\alpha>0$, the source defines
$M(t)=\alpha/[1-\alpha(1-t)]$. Its $f(P)$ is the finite real limit
as $t\to P$ of
$\binom{N-1}{m} M(t)^m/\sum_{r=0}^m\binom{N-1}{r} M(t)^r$
along the domain where both denominators are nonzero. The limit must
exist for every $P\ge0$, including the endpoint and any removable pole
on that half-line.
[Formula and remarks](https://arxiv.org/pdf/1511.00291v5#page=2) · [Conjecture 8](https://arxiv.org/pdf/1511.00291v5#page=6) · [Issue #45426](https://github.com/the-omega-institute/trureturing/issues/45426)

## Motivation

Convexity controls the shape of the Engset function in the fixed-point
computation. The paper's Lemma 2 proves convexity on
$[1-1/\alpha,\infty)$. When $\alpha>1$, the conjecture additionally
covers the interval from zero up to that pole.
[Lemma 2](https://arxiv.org/pdf/1511.00291v5#page=2)

## Gap

The source's Lemmas 9–11 already provide the general translation and
ratio tools. The substitution $y=P+1/\alpha$, followed by the choice
$A=H'$ and $B=(yH)'$, connects those tools to the full half-line.
Karp and Sitnik's coefficient pairing explains the sign of the derivative
numerator. The source limit also needs agreement on a nontrivial
punctured raw-domain filter.
[Source method](https://arxiv.org/pdf/1511.00291v5#page=6) · [Karp–Sitnik, Lemma 1](https://arxiv.org/pdf/0902.3073v1#page=10)

## Route

Write $C=\binom{N-1}{m}$ and $H(y)=\sum_{r=0}^m
\binom{N-1}{r}(y-1)^{m-r}$. For $N=m+1$, $H(y)=y^m$.
For $N\ge m+2$, Pascal's identity gives the coefficients
$a_k=\binom{N-2-k}{m-k}$ for $0\le k\le m$. The coefficients, extended
by zero, give $H(y)>0$ for $y>0$. Factoring the raw denominator as
$M(t)^m H(t+1/\alpha)$ shows agreement with the continuous reciprocal
$C/H(t+1/\alpha)$ near every $P\ge0$ away from the pole. The raw
punctured filter equals the ordinary two-sided punctured real filter.
At $P=1-1/\alpha$ the extension equals $C/H(1)=1$.

The shifted coefficients are log-concave with interval support. The
balanced-product inequality gives $a_{i+1}a_j-a_i a_{j+1}\ge0$ for
$i<j$. Pairing unequal indices in $AB'-A'B=2(H')^2-HH''$ gives
nonnegative contributions for $y>0$. The top pair $i=m-1,j=m$ is
positive. Consequently the reciprocal has positive second derivative,
which implies convexity on the closed nonnegative half-line.
[Balanced-product inequality](../Blueprint/D5/S3/Analytic/KarpZhangReciprocal/Result.md)

## Falsifier

A failure of a finite raw-domain limit at an admissible $P$ or a
violating Jensen triple with nonnegative arguments and weight in
$[0,1]$ would falsify the conclusion.

## Evidence

The Lean theorem conjecture8 gives a real function with the pointwise
finite limits and convexity on $[0,\infty)$. Nontriviality of the
punctured filters makes the values unique on this interval.
[Lean source](../D5/S3/Analytic/Engset/Conjecture8.lean)

## Triage

### What the settlement shows

**Proved in Lean.** The frozen theorem
`D5/S3/Analytic/Engset/Conjecture8.conjecture8` establishes Conjecture 8
for $0<m<N$ and $\alpha>0$, with finite raw-domain limits and convexity
on $[0,\infty)$. In the translated variable $y=P+1/\alpha$, the witness
is $C/H(y)$. Log-concavity with interval support makes the paired
terms in the weighted determinant $y(AB'-A'B)=y(2(H')^2-HH'')$
nonnegative, where $A=H'$ and $B=(yH)'$. The top pair $(m-1,m)$
contributes $m(m+1)y^{2m-1}>0$ since $a_m=1$ and $a_{m+1}=0$.
With $C,H>0$ for $y>0$, the checked
proof gives positive curvature of the extension for $P>-1/\alpha$
and uses strict convexity on $[0,\infty)$ to conclude convexity. For
$\alpha>1$ this covers $[0,1-1/\alpha)$ below the range of Lemma 2.
At $P=1-1/\alpha$ the extension takes the value $1$, including the
endpoint $P=0$ when $\alpha=1$.
[Lean proof](../D5/S3/Analytic/Engset/Conjecture8.lean) · [Lemma 2, PDF p. 2](https://arxiv.org/pdf/1511.00291v5#page=2)

**Newton convergence via the paper's proof.** Section 6 says Conjecture 8
would remove $\alpha\le1$ from all claims in the paper, highlighting
Newton convergence. Theorem 6 states that restriction for starts
$P_0\in[0,1]$. In its proof, replace the appeal to Lemma 2 for convexity
on $[0,1]$ by the settled conjecture. Lemma 1 gives $g'=f'-1<0$ for
$g(P)=f(P)-P$, and Theorem 3 supplies its zero $P^\star\in[0,1]$.
If $g(P_0)<0$, the first Newton iterate is a weighted average of
$f(P_0)$ and $P_0$, both in $[0,1]$ since $0<f(P_0)<P_0\le1$ in
that case. The tangent inequality gives $g(P_1)\ge0$. Lemma 13 then
gives convergence from below, starting at $P_0$ if $g(P_0)\ge0$ and
at $P_1$ otherwise. This extends the paper's Newton argument to every
$\alpha>0$ under the same count and starting-point hypotheses. The
Lean theorem supplies the convexity premise, and the convergence
argument uses the paper's results.
[Theorem 6, PDF p. 3](https://arxiv.org/pdf/1511.00291v5#page=3) · [Section 6, PDF p. 6](https://arxiv.org/pdf/1511.00291v5#page=6) · [Lemma 13, PDF p. 11](https://arxiv.org/pdf/1511.00291v5#page=11) · [Proof of Theorem 6, PDF p. 12](https://arxiv.org/pdf/1511.00291v5#page=12)

**Scope of the fixed-point claims.** Full convexity also supplies the
derivative monotonicity used in the proof of Theorem 4. Extending that
proof and its fixed-point corollaries requires a separate argument
for the iteration domain. For $\alpha>1$, Lemma 1 and the pole value
give $f(0)>f(1-1/\alpha)=1$, so the proof's invariant interval
$[0,1]$ fails.
[Theorem 4 and Corollary 5 proofs, PDF p. 10](https://arxiv.org/pdf/1511.00291v5#page=10) · [Corollary 12 proof, PDF p. 11](https://arxiv.org/pdf/1511.00291v5#page=11)

## ASSUMED-UNVERIFIED

The bounded search in #45426 found no earlier publication explicitly
settling Conjecture 8. The full text of the citing 2020 IPTV chapter and
priority beyond the screened sources remain unverified.
[Literature screen](https://github.com/the-omega-institute/trureturing/issues/45426)
