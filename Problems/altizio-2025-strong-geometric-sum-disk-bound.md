---
slug: altizio-2025-strong-geometric-sum-disk-bound
bibkey: altizio2025stern
doi: 10.48550/arXiv.2511.03847
url: https://arxiv.org/abs/2511.03847v1
triage: theorem
motivation_gids:
  - D5/S3/Zeros/AltizioGeometricSumDisk.result
---

# Altizio's geometric-sum lower bound on the disk

## Problem

In *Zeros of Stern polynomials in the complex plane*, David Altizio asks
for the bound $|(z)_n|\ge \min(n,2\pi)$ on $B$ in Section 4.3, p. 19,
Remark 3(2). Section 2 defines $(z)_n=1+z+\cdots+z^{n-1}$ for positive
integers $n$, including the value $n$ at $z=1$. Section 3 defines
$B=\{z\in\mathbb C:|z-2|\le1\}$. [arXiv:2511.03847v1, PDF p. 19](https://arxiv.org/pdf/2511.03847v1#page=19)

The exact claim is

$$
\forall n\in\mathbb N,\quad 0<n\ \Longrightarrow\
\forall z\in\mathbb C,\quad |z-2|\le1\ \Longrightarrow\
\min(n,2\pi)\le\left|\sum_{k=0}^{n-1}z^k\right|.
$$

Here $n$ is cast to $\mathbb R$ inside the minimum. The disk condition
in Lean is the literal norm inequality, and the finite sum runs over
`Finset.range n`. Both the interior and the boundary are quantified.

## Motivation

The estimate gives a uniform lower bound on the modulus of the unnormalized
geometric sum on Altizio's disk. The existing
`D5/S3/Zeros/AltizioGeometricSumDisk.result` addresses Remark 4, which
classifies the positive lengths for which the different bound $n|z|$
holds throughout the same disk. The suggested limit in Remark 4 concerns
$|(z)_n/z|$. [Issue #44313](https://github.com/the-omega-institute/trureturing/issues/44313)

## Gap

Remark 3(2) calls for one inequality covering all positive lengths and
every point of the closed disk. The proof needs a uniform estimate for
unbounded $n$ as well as exact bounds for the finitely many lengths below
its analytic threshold.

## Route

Write $G_n(z)=\sum_{k=0}^{n-1}z^k$. A zero of $G_n$ would be an $n$th
root of unity by $(z-1)G_n(z)=z^n-1$. The disk meets the unit circle
only at $1$, where $G_n(1)=n>0$. Apply the maximum modulus principle
to $1/G_n$ to find a boundary point with $|G_n|$ at most its value at
the given disk point.

On the boundary set $u=|z-1|^2$. The identities $2\Re z=2+u$ and
$|z|^2=1+2u$ yield the integer polynomial recurrence

$$
Q_0=0,\qquad Q_1=1,\qquad
Q_{n+2}=(2+X)Q_{n+1}-(1+2X)Q_n+(1+2X)^{n+1}+1.
$$

For $n\le15$, $Q_n(u)=|G_n(z)|^2$, with $Q_n(0)=n^2$ handling $z=1$.
Exact coefficient certificates have the form
$Q_n(X)=n^2+a_nX+b_nX^2+X^3H_n(X)$, where $H_n$ has nonnegative integer
coefficients. For $1\le n\le11$ all coefficients are nonnegative,
so $Q_n(u)\ge n^2$. For $12\le n\le15$ the quadratic coefficient
is positive and completing the square gives $Q_n(u)>100$.
The positive constants $4b_n(n^2-100)-a_n^2$ in length order are
$230384$, $398840$, $572663$ and $717500$. Since $2\pi<10$, these
certificates suffice for every $1\le n<16$.

For $n\ge16$, conjugation reduces the boundary to its upper semicircle.
At $z=1$ the sum is $n$. At the other points write $s=|z-1|$,
$r=|z|$, $x=ns$ and $\phi=n\arg z$. The proof uses

$$
s^2|G_n(z)|^2=(r^n-1)^2+4r^n\sin^2(\phi/2).
$$

For $x\le4\pi/3$ a sine lower bound supplies the estimate.
For $4\pi/3<x<2\pi$ a completed square combines the radial and angular
lower bounds. For $x\ge2\pi$ the radial growth alone suffices. These
cases give $|G_n(z)|>2\pi$ on the boundary for $n\ge16$, and the
boundary minimum argument transfers the required inequality to the disk.

## Falsifier

A positive natural $n$ and a complex $z$ with $|z-2|\le1$ and
$|G_n(z)|<\min(n,2\pi)$ would refute the exact claim. Source fidelity
depends on the positive-length range, the inclusive disk condition,
and the modulus of the full sum beginning at $k=0$.

## Evidence

`D5.S3.Zeros.AltizioStrongDiskBound.claim` defines the exact statement and
`D5.S3.Zeros.AltizioStrongDiskBound.result : claim` is the corresponding
theorem. The Blueprint Scribe binds the dossier to `result` with
`OpenProblemResolutionClaim(Proved)`.

The canonical Lean proof compiles with axiom closure `Classical.choice`,
`Quot.sound`, and `propext`.
[Lean source](../D5/S3/Zeros/AltizioStrongDiskBound.lean)

`Reg` reports `declared_validated` for the left operand $\min(n,2\pi)$.
The intervention increases this operand by one, which fails at $n=1$.
[Reg source](../Reg/D5/S3/Zeros/AltizioStrongDiskBound.lean)

The DOI matches the source identity in the Library note
`D5/L/Zeros/altizio2025stern`. The PDF locator pins v1 and p. 19.
[Library note](../Library/Zeros/altizio2025stern.md) · [DOI](https://doi.org/10.48550/arXiv.2511.03847) · [Pinned PDF](https://arxiv.org/pdf/2511.03847v1#page=19)

## Triage

Theorem. The single target in #44313 is the universal lower bound in
Remark 3(2). The finite threshold $16$ is the start of the analytic
proof. The theorem includes every positive length.

## ASSUMED-UNVERIFIED

Literature completeness and the absence of an independent settlement
outside the sources recorded for #44313 are unverified.
