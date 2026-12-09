---
bibkey: tu2026algebrapagecurve
authors: Jingxin Tu, Pim van den Heuvel, Jeremy van der Heijden, Erik Verlinde
year: 2026
title: A Page Curve for Generalized Entropy from Algebra Inclusions
doi: null
url: https://arxiv.org/abs/2612.11891v1
claim: "A finite-index inclusion supplies a two-sided generalized entropy bound. Section 5 asks for additional physical input to compare entropies at infinite index."
strata_touched:
  - D5/S3/Quantum/Information/OrthogonalRecordEntropy
license: citation-only
triage: anchor
---

# Conditional entropy under an energy cutoff

In the matrix example, the black hole side of equation (2.8) is minus
the entropy of the emitted system conditioned on the retained system.
For a type I tensor factor, choose a Hamiltonian with ground energy
$h_0$ and an unbounded discrete spectrum of finite multiplicity. Compare the original
conditional entropy with that of the normalized projection onto energies
at most $L$. The mean energy bound $E$ and Hamiltonian are independent
inputs. The general infinite-index trace comparison remains open.
[Source, Sections 2 and 5](https://arxiv.org/html/2612.11891v1)

For $h_0<E<L$, let $F_{\leq L}(x)$ and $F_{>L}(y)$ be the sector entropy
suprema at mean energies at most $x$ and $y$. Over
arbitrary quantum side information, the worst error in either sign is

$$
\sup_{(1-q)x+qy\leq E}\bigl[h(q)+q(F_{\leq L}(x)+F_{>L}(y))\bigr],
$$

where $q$ is the discarded probability and the energies must be
feasible in their sectors. The binary entropy $h(q)$ survives when the
side-information marginals coincide. Purifying the retained sector and
taking a product in the discarded sector realizes the positive error.
Purification duality gives the negative error. The proof and the
finite-dimensional formalization target are recorded in the request.
[Exact optimization and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1884)

As $L$ grows, the worst error tends to $(E-h_0)\beta_c$, where
$\beta_c$ is the convergence abscissa of $\operatorname{Tr}e^{-\beta H}$.
Uniform convergence holds exactly when this abscissa is zero. A
counting function asymptotic to $K L^d$ gives error asymptotic to
$(d+1)(E-h_0)\log L/L$. Winter bounds the normalized projection error.
Shirokov's entropy discontinuity theorem gives the same spectral
coefficient for ordinary entropy along energy-bounded sequences.
[Winter, Section IV](https://arxiv.org/html/1507.07775v6#S4) · [Shirokov, Proposition 4](https://arxiv.org/html/1602.05930v1#S3.SS4)

## Limited quantum side information

Shift the Hamiltonian to ground energy zero and write $E$ for the
excitation budget. For a memory of dimension $r$, let $e_i$ be the
discarded energies in increasing order, including multiplicity.
Define $b_L(r)$ by $\sum_{i=1}^r e^{-b_L(r)e_i}=1$. If some Gibbs
partition function is finite, the supremum of
$S(C|B)_{\rho_{\leq L}}-S(C|B)_\rho$ is
$E b_L(r)+O_{E,H}(\log(L)/L)$, uniformly in $r$. The root follows
from the maximum entropy per unit of energy at Schmidt rank at most
$r$. A purified tail with the optimizing Gibbs weights attains the
main term.

For the positive signed error, the exact cutoff formula replaces the
unrestricted low-sector entropy by its maximum at rank at most $r$.
The high-sector term stays unrestricted. The formula follows by
minimizing conditional entropy over the convex energy-constrained
head state set, whose extreme points are pure states.

If $\log N(t)/t\to\beta_c$ for the spectral counting function and
$\log r(L)/L\to\kappa$, this signed supremum tends to
$E\min(\beta_c,\kappa)$. The opposite signed supremum tends to
$E\beta_c$ even for a trivial side register. A lacunary spectrum
with the same Gibbs abscissa can make the first limit fail. For
$N(t)\sim Kt^d$ and $r(L)\geq2$ with $\log r(L)/\log L\to\kappa$,
the negative signed supremum is asymptotic to
$(1+\min(d,\kappa))E\log L/L$. For every
fixed $r\ge 2$ the signed decrease is asymptotic to $E\log(a)/a$,
where $a$ is the least discarded energy. For $r=1$ it has order
$1/a$. The memory restriction specifies side information available
at the observation. An erasure work calculation also requires a
physical memory model.
[Signed formulas and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1887)
