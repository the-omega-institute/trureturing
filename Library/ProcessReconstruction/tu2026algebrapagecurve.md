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
