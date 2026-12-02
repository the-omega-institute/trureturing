---
slug: gajdzica-et-al-2026-rectangle-partition-error-terms
bibkey: gajdzica2026asymptotics
doi: 10.48550/arXiv.2611.37813
url: https://arxiv.org/pdf/2611.37813v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/OverpartitionThreshold
---

# Effective error terms for rectangle partitions

## Problem

Gajdzica, Visser, Zakarczemny and Żmija ask in arXiv:2611.37813v1, §6(1).
[Versioned paper](https://arxiv.org/pdf/2611.37813v1)

> (1) Error terms. Determine the rate in $p(m,n)/U_m(mn) \to 1$ and an
> effective error term in Theorem 1.2. Determine also the range of
> $m=m(n)$ for which Theorem 1.2 remains valid.

For positive integers $m\le n$, $p(m,n)$ counts multisets of positive
integer-sided rectangles that admit an axis-parallel tiling of the host.
A type and its quarter-turn are identified, and each realizable
multiset counts once. The relaxed count $U_m(N)$ uses sorted types
$(a,c)$ with $1\le a\le m$ and $c\ge a$ of total area $N$, with no
upper bound on $c$. The registered target is an effective bound
$0\le 1-p(m,n)/U_m(mn)\le C_m\log(2n)/\sqrt n$ for each fixed $m$
and every integer $n\ge N_m$. [Issue #37103](https://github.com/the-omega-institute/trureturing/issues/37103) ·
[Registration](https://github.com/the-omega-institute/trureturing/issues/37103#issuecomment-7299823797)

## Motivation

The ratio tests whether the product that counts relaxed multisets gives
the tiling count to the accuracy needed for a coefficient expansion.
The frozen OverpartitionThreshold module contains shiftEquiv, which
deletes or adjoins prescribed copies of a part in an ordinary partition
of fixed total size. The matching step here deletes or adjoins a
prescribed rectangle type in the relaxed multiset, including when
different types share the same area.
[Existing partition equivalence](../D5/S3/Combinatorics/Partitions/OverpartitionThreshold.lean)

## Gap

Theorem 1.2 gives a leading equivalent for each fixed width. An
effective estimate requires control of the exact-area conditioning
loss and enough reserve capacity to repair all integer lane gaps. A
growing-width assertion also requires uniform coefficient and packing
estimates. Write $\mathcal L_m(mn)$ for the leading term of Theorem 1.2.
The range for $p/\mathcal L_m\to1$ and the range for $p/U_m\to1$ are
separate questions. [Detailed estimates](../Library/Asymptotics/gajdzica2026asymptotics.md)

## Route

Condition independent geometric multiplicities on total area $mn$.
Use width-specific slabs, disjoint rod pairs with length differences
$d$ and $1$, and a final lane that receives the compensating changes
in length. Fourier inversion bounds the conditioning denominator.
For the coefficient estimate, separate the finite factors from the
Euler product and use the Dedekind eta transformation at the main
saddle together with global angular damping from the width-one
factors. At varying widths, normalize the coefficient integral by
its positive-real finite-product factor, use width-specific slabs
and descending rod lengths in the relative range, and bound the
coefficient above that range by the finite product at the positive
real saddle. The width-two constant follows from the no-subsum upper
bound and a matching long-rod obstruction.
[Proofs and effective thresholds](../Library/Asymptotics/gajdzica2026asymptotics.md)

## Falsifier

For any claimed pair of explicit constants $C_m,N_m$, a computed
defect above $C_m\log(2n)/\sqrt n$ at an integer $n\ge N_m$ refutes
those constants. To refute the registered order itself, a fixed width
with an unbounded value of $\sqrt n(1-p(m,n)/U_m(mn))/\log(2n)$
along an unbounded sequence of $n$ would suffice.

## Evidence

At $m=1$ the defect vanishes. For each fixed $m\ge2$ and all
$n\ge N_m$, the written proof bounds the defect between
$U_m((m-1)n-1)/U_m(mn)$ and $B_me^{-b_m\sqrt n}$ with computable
$B_m,b_m,N_m>0$. At width two the sharp logarithmic rate is
$-2\sqrt{\zeta(2)}(\sqrt3-\sqrt2)$ after division of the logarithm
of the defect by $\sqrt n$. Both counts have an effective normalized
expansion through every fixed order at fixed width. The Library note's
§§1–2 reproduce and adapt the earlier public version by `loning` on
issue #37103. The common passages come from the same project posting.
The coefficient expansion and sharp width-two rate extend that post.
[Library proof and source locators](../Library/Asymptotics/gajdzica2026asymptotics.md) ·
[Earlier fixed-width proof](https://github.com/the-omega-institute/trureturing/issues/37103#issuecomment-7300321500)

Put $A=\zeta(2)H_m$, $t=\sqrt{A/(mn)}$ and $\lambda=m^4t$.
Uniformly over all $1\le m\le n$, the absolute error in approximating
$p/\mathcal L_m$ by $e^{-\lambda/16}$ tends to zero. For each fixed
$K>0$, uniformly over $\lambda\le K\log(2A)$, both $p/\mathcal L_m$ and
$U_m/\mathcal L_m$ are $(1+o(1))e^{-\lambda/16}$ and $p/U_m\to1$.
[Public crossover and width-two proof](https://github.com/the-omega-institute/trureturing/issues/37103#issuecomment-7300801534)

## Triage

Theorem. The written proofs give a quantitative answer to the registered
fixed-width target, effective fixed-width coefficient errors, and the
exact range of Theorem 1.2. Along any integer sequence $1\le m\le n$ with
$n\to\infty$, $p\sim\mathcal L_m$ holds if and only if $m^7H_m=o(n)$.
Lean evidence covers the paired-rod exchanges, the adjacent-length
residue decomposition, and two cleared polynomial identities used in
the crossover proof.

## ASSUMED-UNVERIFIED

The sharp exponential constant and the existence of a sharp
logarithmic limit at fixed widths $m\ge3$ remain undetermined here.
When $\lambda/\log(2A)\to\infty$, the proof gives absolute accuracy for
$p/\mathcal L_m$. A relative crossover equivalent and the behavior of
$p/U_m$ there remain undetermined here. The quantitative scope of Tony
Newton's privately communicated proof of the fixed-width equivalent
remains unverified. [Original preprint §1.2 and reference 17](https://arxiv.org/pdf/2611.37813v1)
