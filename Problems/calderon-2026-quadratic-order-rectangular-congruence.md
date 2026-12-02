---
slug: calderon-2026-quadratic-order-rectangular-congruence
bibkey: calderon2026rectangular
doi: 10.48550/arXiv.2608.00347
url: https://arxiv.org/abs/2608.00347v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Congruence/QuadraticOrderMoments/CalderonReciprocalMoments.result
---

# Calderon's rectangular congruence in an inert imaginary quadratic order

## Problem

Conjecture 6.4 in Kevin Calderon's arXiv:2608.00347v1, §6.1, PDF page 20,
asks for the adjacent-scale congruence and convergence
$$R_k-R_{k-1}\in p^{3k}\mathcal O_{\omega,p}\quad(k\ge1),
\qquad (R_k)_{k\ge0}\text{ converges in }\mathcal O_{\omega,p},$$
where $R_k=R_\omega(p^kA,p^kB;p^kC,p^kD)$ and
$A\ge C\ge1, B\ge D\ge1$ are integral coordinates.
The basis is $(1,\omega)$ with $\omega^2-T\omega+N=0$,
$T,N\in\mathbb Z$. The discriminant $\Delta=T^2-4N$ is negative.
The rational prime $p>5$ satisfies $p\nmid\Delta$ and
$(\Delta/p)=-1$. In equation (6.2), the numerator runs over
$0\le n<C, 0\le m<D$ with factors $A+B\omega-(n+m\omega)$.
The denominator runs over $1\le n\le C, 1\le m\le D$ with factors
$n+m\omega$.

## Motivation

The result extends the inert-prime Gaussian Ljunggren–Jacobsthal
congruence to the specified imaginary quadratic orders. The
translation uses the fixed ordered basis, on which the rectangular
coefficient depends.

## Gap

Calderon's §6.1 sketches the Newton-identity and translated-block
argument conditional on Conjecture 6.3. The two reciprocal moment bounds
are available in `CalderonReciprocalMoments.result`.
The general-order proof needs the identification with the literal
source ratio, integral lifts at every scale and cancellation
in the adjacent-scale recurrence.

## Route

Reverse both numerator indices. This translates the positive denominator grid
by $(A-C,B-D)$, giving $(A-C+1,B-D+1)$ as its lowest point.
Count simultaneous coordinate multiples of $p$. Recursive
factorization of the full rectangles establishes integrality at arbitrary
natural translates. At adjacent scales the divisible factors yield equal
powers of $p$ and the previous ratio. The complementary, filtered factors
are units. In a block translated by $p^k t$, the first reciprocal moment
is divisible by $p^{2k}$ and the second by $p^k$. Newton's identity then
gives the $p^{3k}$ bound on the difference of translated products.
Tiling the filtered rectangles propagates this bound. The resulting
differences make both p-adic coordinates Cauchy, and the coordinate
equivalence gives the limit in the integral order.

## Falsifier

An admissible tuple with a nonintegral scaled ratio, or with a difference
outside $p^{3k}\mathcal O_{\omega,p}$ at some $k\ge1$, would contradict
the corresponding assertion. Exact correspondence must include
$A=C$ or $B=D$, the scale-zero lift, the positive block endpoints,
and both coordinate divisibility tests used together.

## Evidence

`CalderonRectangles.conjecture64` expresses all adjacent differences as
the image under `intoK` of a multiple of $p^{3k}$ and constructs a sequence
in `R` and a limit in `R` with the induced coordinate topology.
The injectivity of `intoK` identifies this with divisibility of differences
of the integral lifts. `padicOrder_tendsto_iff` identifies convergence
with eventual congruence modulo every power of $p$. The translated block
uses both components of the frozen Conjecture 6.3 theorem.

## Triage

- Proved at the full scope above by the frozen declaration
  `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.conjecture64`.
  [Scope and source correspondence](https://github.com/the-omega-institute/trureturing/issues/37194#issuecomment-7308816947)
- Calderon's §6.1 provides the reduction. At $(T,N)=(0,1)$, choose $\omega=i$.
  The relevant inert primes are $p>5$ with $p\equiv3\pmod4$.
  Theorem 1.2 and Corollary 6.2 already give the Gaussian congruence and
  convergence. Lemma 2.1, Lemmas 3.2–3.3 and (3.8) supply the Gaussian
  antecedents for integrality, block translation and cancellation.
  Calderon credits [Kalinin](https://arxiv.org/abs/2504.07978) for the
  earlier Gaussian conjecture and Wolstenholme antecedent.
- Conjecture 6.5 remains open in this delivery. It uses the same coefficient
  and inert setting with digit ranges $1\le\gamma\le\alpha\le p-1$ and
  $1\le\delta\le\beta\le p-1$. The source derives Frobenius strip
  factorizations for that question independently of the reciprocal moments.
  The local field and coefficient provide common definitions for that work.

### What the settlement shows

- **Proved.** The counting argument applies to every natural translate
  of the positive grid. The adjacent-scale recurrence uses that integrality
  together with both reciprocal moments to keep the successive differences
  in the stated ideals. The convergence proof applies completeness in each
  of the two p-adic coordinates.
- **Open.** Sharpness and extensions beyond the stated order and prime
  hypotheses remain open. Conjecture 6.5 has its own digit-range conditions
  and no reciprocal-moment premise.

## ASSUMED-UNVERIFIED

Priority among all possible prior full-order proofs is unverified.
