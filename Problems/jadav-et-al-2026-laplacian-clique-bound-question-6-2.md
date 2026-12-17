---
slug: jadav-et-al-2026-laplacian-clique-bound-question-6-2
bibkey: jadavmallikpantsingh2026laplacianclique
doi: 10.48550/arXiv.2612.08737
url: https://arxiv.org/abs/2612.08737v1
triage: theorem
motivation_gids:
  - D5/S3/SpectralTopology/HermitianEigenvaluePerturbation.exists_submodule_forall_unit_eigenvalue_le_re_inner
---

# Laplacian clique bounds for every fixed interior edge probability

## Problem

For a fixed real $p$ in $(0,1)$, Jadav, Mallik, Pant and Singh ask whether
the Laplacian quotient $B_L$ is asymptotically almost surely defined and a
valid lower bound for the clique number in $G(n,p)$, and for which such
$p$ it is asymptotically almost surely stronger than the Wilf quotient
$B_W$ and the Elphick–Wocjan quotient $B_A$.
[Section 6, question 2](https://arxiv.org/html/2612.08737v1#S6.I1.i2)

## Motivation

Theorem 4.6 gives $B_W<B_A<B_L\leq\omega(G)$ asymptotically almost surely
when $p=1/2$. The fixed-parameter question permits every $0<p<1$. The frozen Hermitian
eigenvalue result supplies a spectral subspace used in the rank-one
interlacing argument.
[Theorem 4.6](https://arxiv.org/html/2612.08737v1#S4.Thmtheorem6)

## Gap

The source gives the half-density result. The literature search recorded
in the preregistration found related spectral estimates and limiting laws
without an exact settlement across the full interior range.
[Preregistration #42427](https://github.com/the-omega-institute/trureturing/issues/42427)

## Route

For each fixed real $0<p<1$, draw a labeled simple graph on $\mathrm{Fin}(n)$
from Mathlib's binomial random graph law with that edge probability. For
$n>0$ let $\lambda_1$ be the largest adjacency eigenvalue and set
$\bar d=2|E|/n$. Define
$s_A=\sum_{\lambda_i>0}\lambda_i^2$ and
$s_L=\sum_{\mu_i<\bar d}(\bar d-\mu_i)^2$ for the combinatorial Laplacian
eigenvalues $\mu_i$. Both spectra are counted with multiplicity. The
probability tends to one as $n\to\infty$ that all three denominators
$n-\lambda_1$, $n-\sqrt{s_A}$, and $n-\sqrt{s_L}$ are positive and

$$B_W < B_A < B_L < \omega(G).$$

Each quotient has numerator $n$ and its corresponding denominator.
The event is empty at $n=0$. The probability has codomain
$\mathbb{R}_{\geq 0}\cup\{\infty\}$. The limit takes $p$ fixed before
$n$ varies.

For the centered adjacency and Laplacian matrices, the first four
normalized trace expectations converge to $(0,1,0,2)$ and $(0,2,0,9)$,
respectively. The proof bounds their variances by a constant times $1/n$
using the joint Bernoulli law, cancellation, and a count of the surviving
edge-word pairs. Chebyshev gives the corresponding concentration.
Spectral estimates use these moments to separate the squared energies
and bound the Laplacian denominator. Independent fixed-size vertex blocks
supply a clique above the resulting quotient with probability tending to one.

## Falsifier

An interior fixed $p$ for which the probability of the full comparison
event fails to tend to one would falsify the target. The event uses the
actual clique number, all three positive denominators, and three strict
inequalities on the same graph.

## Evidence

The Lean declaration is `Jadav42427.section6_question2`. The event uses
Mathlib's real Hermitian eigenspectra and `SimpleGraph.cliqueNum`.
[Equations (1)–(3)](https://arxiv.org/html/2612.08737v1#S1.E1) ·
[Preregistration #42427](https://github.com/the-omega-institute/trureturing/issues/42427)

### Information-escape audit

The theorem-to-probability-family registration compiled. Its source
selector remains unresolved with `IE-C050` because the raw measure uses
the proofs that the fixed edge probability lies in the open unit interval.
The remaining public declaration audits have the same tracking issue.
[Registration #42486](https://github.com/the-omega-institute/trureturing/issues/42486)

## Triage

Tier 1 under §3.6 as a named question in a recent paper. The target scope
is the fixed-density comparison stated in the preregistration.

## ASSUMED-UNVERIFIED

Forward-citation completeness remains unverified.
