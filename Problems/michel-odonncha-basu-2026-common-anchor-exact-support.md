---
slug: michel-odonncha-basu-2026-common-anchor-exact-support
bibkey: michelodonnchabasu2026spectralangles
doi: 10.48550/arXiv.2612.12926
url: https://arxiv.org/html/2612.12926v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/CommonAnchorSpectralAngles.exact_spectral_angle
  - D5/S3/Combinatorics/SpectralGraph/CommonAnchorSpectralAngles.six_cycle_support_contrast
---

# Exact spectral angles for common-anchor cycles

## Problem

Michel, O’Donncha and Basu ask in §6 whether the angular characterisations
and sufficient conditions extend to matrices having nonzero weight on every
prescribed edge. The family considered here is their directed spanning cycle
with common-anchor returns. [Section 6](https://arxiv.org/html/2612.12926v1#S6)
· [Theorem 4.2](https://arxiv.org/html/2612.12926v1#S4.Thmtheorem2)
· [Issue #42823](https://github.com/the-omega-institute/trureturing/issues/42823)

### Exact statement

Let $N\ge2$ and add distinct returns $\ell_j\to1$, $1\le\ell_j<N$,
to the directed $N$-cycle. The choice $\ell_j=1$ is the optional anchor
loop. The arc $u\to v$ corresponds to $A_{vu}\ne0$ and all nonedges have
zero entries. Set $q_j=N-\ell_j$ and take $0<\theta<\pi$. Write
$s_j=\sin(q_j\theta)$, $c_j=\cos(q_j\theta)$,
$S=\sin(N\theta)$ and $C=\cos(N\theta)$.

An exactly supported real matrix has eigenvalue $r e^{i\theta}$ at a given
$r>0$ precisely under one of these conditions.

- All $s_j$ vanish and $S=0$.
- Some $s_j$ is nonzero, and neither obstruction holds. The first
  obstruction is $S=0$ with exactly one nonzero $s_j$. The second is
  the existence of a real $\kappa$ with $c_j=\kappa s_j$ for every $j$
  and $C=\kappa S$.

The Lean theorem uses zero-based vertices $0,\ldots,n$ with $N=n+1$.
A source index $j$ in its chord set corresponds to $\ell=j+1$ and
deficit $n-j$. The result allows the empty chord set, every real angle,
and every fixed nonzero real radius.

## Motivation

Theorem 4.2 and Proposition 4.6 give permissive-support angular
realisability conditions for this family. Requiring every prescribed edge
to carry a nonzero weight changes the feasible coefficients of the
characteristic polynomial. The exact angle criterion and the six-vertex
contrast address this change.

## Gap

The Section 6 question requires a classification with every prescribed
weight nonzero. For the common-anchor family the additional requirements
are the nonvanishing of each chord coefficient and of the constant
coefficient. The criterion above characterises when these simultaneous
requirements can be met.

## Route

The determinant is monic. Its other terms are the negatives of the
products around the directed cycles times the monomials of the corresponding
deficits, with deficit zero for the spanning cycle. Setting the shifts to
one makes every nonzero chord coefficient $a_j$ and nonzero constant
coefficient $b$ independently realisable.

At unit radius the imaginary equation is $\sum_j s_j a_j=-S$ and the
real equation prescribes $b=-C-\sum_j c_j a_j$. The two obstructions
describe when one of the forbidden zero conditions holds on the entire
solution space. Otherwise a finite union of proper affine hyperplanes
leaves a feasible coefficient vector. When all chord sines vanish and
$S=0$, the full-cycle cosine is nonzero. One of the all-one or all-two
coefficient vectors then gives a nonzero constant coefficient. Scaling the
matrix by a nonzero real number preserves exact support.

## Falsifier

A real matrix of exact support with an eigenvalue at a forbidden angle
and radius would refute the necessity of the criterion. An allowed angle
and radius for which no exactly supported real matrix exists would refute
its sufficiency.

### Six-vertex contrast

Add $4\to1$ and $5\to1$ to the directed six-cycle. At $z=ir$,
the imaginary part of $\det(zI-A)$ is
$-r\,w_1w_2w_3w_4w_8$, using cycle weights $w_1,\ldots,w_6$ and
chord weights $w_7,w_8$ in that order. Every exact weighting excludes
all nonzero imaginary eigenvalues. Cycle weights one and chord weights
two and zero give $z^6-2z^2-1$, which vanishes at $i$ under permissive
support.

The deficits $2,1$ have gcd $1$ dividing $6$. The least positive
nondivisor is $4$, and $2>\lfloor5/4\rfloor$. The exact-support
exclusion at $\pi/2$ disproves direct extensions of both sufficient
conditions to exact support. [Proposition 4.6](https://arxiv.org/html/2612.12926v1#S4.Thmtheorem6)

## Evidence

The native determinant, exact angle criterion and six-vertex contrast are
formalised in `CommonAnchorSpectralAngles`.
[Blueprint](../Blueprint/D5/S3/Combinatorics/SpectralGraph/CommonAnchorSpectralAngles.md)
· [Literature](../Library/LinearAlgebra/michelodonnchabasu2026spectralangles.md)

## Triage

`theorem`. The common-anchor exact-support classification is the resolution
of the scoped Section 6 question, by `exact_spectral_angle`. The
`six_cycle_support_contrast` theorem supplies the witness against direct
extension of the permissive sufficient conditions.

## ASSUMED-UNVERIFIED

The statement concerns real edge weights of either sign on this
common-anchor family. The general topology question and separately
prescribed signs or magnitudes remain open here.
