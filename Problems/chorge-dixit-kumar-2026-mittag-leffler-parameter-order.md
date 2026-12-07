---
slug: chorge-dixit-kumar-2026-mittag-leffler-parameter-order
bibkey: chorgedixitkumar2026mittag
doi: null
url: https://arxiv.org/abs/2612.05967v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.result
---

# Order in the second Mittag-Leffler parameter

## Problem

Chorge, Dixit and Kumar, arXiv:2612.05967v1, §10(2), p. 34.

> For a fixed \(z\), now that the Taylor coefficients \(a_n(z)\) of the entire function \(E_{2,b}(z)\) in variable \(b\) are explicitly known (see (1.22)), it would be nice to find its order.

For every fixed \(z\in\mathbb C\), let
\(F_z(b)=\sum_{n\ge0}z^n g(b+2n)\) with \(g=1/\Gamma\) entire and
\(M_z(r)=\max_{|b|\le r}|F_z(b)|\) for \(r\ge0\).
The order convention is the limsup of
\(\log\log\max(e,M_z(r))/\log r\) as \(r\to+\infty\).
The order-one type is the limsup of \(\log M_z(r)/r\).

## Motivation

Equation (1.21) defines the Mittag-Leffler series. The following text
identifies its entire dependence on \(b\) for any fixed \(z\in\mathbb C\).
Theorem 1.5 computes Taylor coefficients about \(b=1\) for \(z>0\).
The disk and circle maximum conventions agree by the maximum modulus
principle.

## Gap

Rogosin, Giraldi and Mainardi give entire dependence on the parameter
in Proposition 2.2. The growth result cited next to the question varies
\(z\) with the parameters fixed. The scope of the literature check is
recorded in [preregistration #39766](https://github.com/the-omega-institute/trureturing/issues/39766).

## Route

The fixed strip \(1\le\Re w\le2\) gives
\(|g(w)|\le C(1+|\Im w|)^K e^{\pi|\Im w|/2}\) for \(C\ge1\).
The recurrence \(g(w)=w g(w+1)\) transports this bound to \(|w|\le R\)
with the additional factor \((2R+2)^{R+2}\), for \(R\ge2\).
For points to the right of the strip the factors enter as divisors
of modulus at least one. For points to the left, at most \(R+2\)
factors enter, each of modulus at most \(2R+2\).

Choose an integer \(L\ge\max(1,2|z|)\), put \(J=\lceil r\rceil+L\) and
\(R=r+2J\), and write \(U(R)\) for the reciprocal Gamma disk bound.
For \(|b|\le r\) and \(n\ge J\), the real part of \(b+2n\) is at
least \(L\). Two recurrence steps bound the next series term by half
the previous term in norm. The terms through \(J\) each have norm at
most \(\max(1,|z|)^J U(R)\). This gives locally uniform convergence,
entireness and \(M_z(r)\le (J+2)\max(1,|z|)^J U(R)\).
Its logarithm is \(O_z(r\log r)\).

Absolute convergence gives \(F_z(b)-zF_z(b+2)=g(b)\). For integer
\(m\ge1\), at \(b_m=1/2-2m\) the recurrence multiplies
\(|g(1/2)|\) by \(\prod_{k=1}^{2m}(k-1/2)\). The first \(m\) factors
have product at least \(1/2\). The last \(m\) factors are each at least
\(m\). Both \(b_m\) and \(b_m+2\) belong to the disk of radius \(2m\).
Thus \(M_z(2m)\ge |g(1/2)|m^m/(2(1+|z|))\). Taking
\(m=\lfloor r/2\rfloor\) gives an eventual positive lower multiple of
\(r\log r\) for \(\log M_z(r)\). The order quotient therefore converges
to one, and the order-one type quotient tends to \(+\infty\).

## Falsifier

A fixed complex \(z\) whose parameter function fails entireness, whose
order differs from one, or whose order-one type is finite would contradict
the stated conclusion. The two disk bounds apply to every fixed \(z\).

## Evidence

`D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.result` verifies
entireness, attainment on each closed disk of nonnegative radius and the
two limits with the standard axiom closure. Its upper estimate applies
the repository's `GammaVerticalReciprocalBounds.exists_norm_recip_Gamma_le`.
The source-bound escape audit is open. [Reg #39771](https://github.com/the-omega-institute/trureturing/issues/39771)

## Triage

### What the settlement shows

- Proved by `MittagLefflerParameterGrowth.result`. The shift
  \(F_z(b)-zF_z(b+2)=g(b)\) controls the disk maximum from below even if
  cancellation is present at one of the two evaluations. The geometric
  tail and the strip estimate control it from above.
- Proved by the same declaration. The two limits hold for all fixed
  complex \(z\), including \(z=0\), and both are actual limits. The proof
  gives the growth scale \(r\log r\) for the logarithm of the maximum.
- The result supplies the order asked for in §10(2) and the corresponding
  infinite type. Theorem 1.5 is used as source context only. Its formula
  is stated for \(z>0\) and the growth proof uses the defining series.
- Open here. The exact leading constant of \(\log M_z(r)/(r\log r)\)
  and arbitrary first parameters are outside the established result.

## ASSUMED-UNVERIFIED

No additional hypothesis on \(z\) or on zeta zeros enters the proof.
The separate Reg source binding remains open in #39771.
