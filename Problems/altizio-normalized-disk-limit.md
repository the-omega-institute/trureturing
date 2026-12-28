---
slug: altizio-normalized-disk-limit
bibkey: altizio2025stern
doi: 10.48550/arXiv.2511.03847
url: https://arxiv.org/abs/2511.03847v1
triage: theorem
motivation_gids:
  - D5/S3/Zeros/AltizioStrongDiskBound.result
---

# Altizio’s normalized geometric sum on the closed disk

## Problem

David Altizio, *Zeros of Stern polynomials in the complex plane*,
[§4.3, Remark 4, p. 20](https://arxiv.org/pdf/2511.03847v1#page=20),
writes

> However, numerical evidence suggests that the value $\min_{z\in B}|(z)_n/z|$ approaches $2\pi$ as $n\to\infty$.

Here $B=\{z\in\mathbb C:|z-2|\le1\}$ and $(z)_n=\sum_{k=0}^{n-1}z^k$.
Prove the limit for the modulus of the quotient on the entire disk.

### Statement echo

| Source clause | Lean counterpart | Fidelity |
|---|---|---|
| Closed disk | region | Includes the boundary point one |
| Normalized sum | score n z | Norm after division, including the value n at one |
| Minimum | IsLeast (score n '' region) (m n) | Both attainment and comparison for every positive length |
| Limit | Tendsto m atTop (nhds (2 * Real.pi)) | The unused zeroth entry has no effect |

## Motivation

The uniform estimate in [the strong disk bound](../D5/S3/Zeros/AltizioStrongDiskBound.lean)
gives the limiting scale for the numerator. Remark 4 asks whether that
scale survives division by the varying modulus of the argument.

## Gap

The disk permits moduli up to three. A bound on the quotient alone must
therefore localize a minimizing point near modulus one. An upper bound
also needs points whose arguments and radii meet the disk constraint.

## Route

Write $A=2\pi$ and $t=A/n$. The disk is compact and avoids zero.
At a minimizer $z$ with minimum at most $A$, put $r=|z|$.
Then $n(r-1)\le r^n-1\le |z-1|rA\le6A$.
For $n\ge A$ the unnormalized bound now gives a normalized lower
bound $A/(1+6t)$, also valid when the minimum exceeds $A$.

For $0<t<1/2$ put $u=1-2t^2$, $R=1+t^2/u$, $w=R\exp(it)$.
The cosine inequality yields
$u^2(|w-2|^2-1)\le t^4(4t^2-1)\le0$.
Also $|w-1|\ge R\sin t\ge t(1-t^2/6)$.
Since $w^n=R^n$ and $R^n-1\le n(R-1)R^n$, the minimum is at most
$A/((u-At)(1-t^2/6))$ once $u>At$. Both estimates tend to $A$.

## Falsifier

A fixed positive distance from $2\pi$ attained by the normalized
minimum along an unbounded sequence of positive lengths would refute
the limit. Failure of attainment at a positive length would also
contradict the Lean statement.

## Evidence

The [Lean proof](../D5/S3/Zeros/AltizioDiskLimit.lean) establishes
`D5.S3.Zeros.AltizioDiskLimit.result` with the standard axioms
`propext`, `Classical.choice` and `Quot.sound`.
The [Reg file](../Reg/D5/S3/Zeros/AltizioDiskLimit.lean) records the
intervention. The [Library note](../Library/Zeros/altizio2025stern.md)
identifies the paper and the [pinned PDF](https://arxiv.org/pdf/2511.03847v1#page=20)
locates the normalized limit.

## Triage

Tier 1, registered in [#47682](https://github.com/the-omega-institute/trureturing/issues/47682).
The classification for lengths five, six and seven in #20656 addresses a
different sentence of Remark 4. The bound from #44313 concerns the
unnormalized sum. The normalized minimum requires both control of the
modulus of the minimizer and an asymptotically sharp witness.

The proof above resolves the stated limit by squeezing the minimum.
It uses no numerical search. It does not determine the exact minimizers
at finite lengths. The explicit estimates above quantify the convergence.

## ASSUMED-UNVERIFIED

The literature search does not certify the absence of an independent proof.
