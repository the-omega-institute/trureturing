---
bibkey: asgarlighioca2026collision
authors: Shamil Asgarli and Dragos Ghioca
year: 2026
title: Collision of orbits for families of polynomials defined over fields of positive characteristic
doi: 10.1007/s00209-026-04043-2
url: https://arxiv.org/abs/2508.06279v2
claim: "Question 9.9 asks whether every nonadditive polynomial of degree at least two over the algebraic closure of a prime field has infinitely many common-target parameters for every pair of starting points and target."
strata_touched:
  - D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation
license: citation-only
triage: anchor
---

# Common targets in positive characteristic

## Verified locator

Question 9.9, §9.4, equation (9.4.3), on printed page 34 of arXiv v2 asks the following. For a prime $p$ let $K=\overline{\mathbb F}_p$. Given a nonadditive polynomial $g\in K[z]$ of degree at least two and any $\alpha_1,\alpha_2,\beta\in K$, is the set
$$
C_g(\alpha_1,\alpha_2;\beta)
=\{\lambda\in K : \exists m,n\ge 1,\ (g+\lambda)^{\circ m}(\alpha_1)
=(g+\lambda)^{\circ n}(\alpha_2)=\beta\}
$$
infinite? Section 1.1 on page 1 defines $\mathbb N$ as the positive integers and the superscripts as compositional iterates. The two times are independent. [Question 9.9](https://arxiv.org/pdf/2508.06279v2#page=34) · [Notation](https://arxiv.org/pdf/2508.06279v2#page=1) · [Journal DOI](https://doi.org/10.1007/s00209-026-04043-2) · [arXiv v2](https://arxiv.org/abs/2508.06279v2)

Section 9.4 motivates Question 9.9 with Table 8 for $g(z)=z^3+z$ in characteristic five, with starting points $1,3$ and target $2$. Section 9.5, equation (9.5.1), defines the parameter set for $s$ starting points. Question 9.10 on page 35 asks, for a fixed nonadditive $g$ of degree at least two, for the least allowed $s\ge 2$ for which some starting points and target give a finite set. Conjecture 9.1 concerns the family $z^d+\lambda$. [§§9.4–9.5](https://arxiv.org/pdf/2508.06279v2#page=34) · [Question 9.10](https://arxiv.org/pdf/2508.06279v2#page=35)

## Counterexample

Over $\overline{\mathbb F}_2$, take $g(z)=z+(z^4+z)^3$ and choose $\omega$ with $\omega^2+\omega+1=0$. The polynomial is monic of degree $12$. To see nonadditivity, write $A(z)=z^4+z$ and choose $t$ with $A(t)=1$. The values of $A$ at $t,\omega t,t+\omega t$ are $1,\omega,\omega+1$. They all cube to $1$, so $g(t+\omega t)=t+\omega t+1$ and $g(t)+g(\omega t)=t+\omega t$.

For every $\lambda$, the iterates of $g+\lambda$ commute with translations by elements of $\mathbb F_4$, since $A$ is additive and vanishes on that subfield. The two putative hits of $\omega$ from $0$ and $1$ would give hits of $\omega$ and $\omega+1$ from $0$. The first hit makes $0$ periodic. Either nonzero translation hit must occur at the halfway position of that least-period orbit. The distinct targets therefore cannot both occur. Thus $C_g(0,1;\omega)=\varnothing$ over the full algebraic closure for all positive iterate times. For this polynomial, Question 9.10 has minimum $s=2$.

The bounded literature search associated with the problem identified no independent resolution in its searched scope. Literature completeness and priority are ASSUMED-UNVERIFIED. [Issue #41668](https://github.com/the-omega-institute/trureturing/issues/41668)
