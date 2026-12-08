---
slug: asgarli-ghioca-2026-common-target
bibkey: asgarlighioca2026collision
doi: 10.1007/s00209-026-04043-2
url: https://arxiv.org/abs/2508.06279v2
triage: theorem
motivation_gids:
  - D5/S1/Dynamics/PeriodicOrbits/OrbitCounting.orbit_phase_decomposition
---

# Asgarli–Ghioca Question 9.9 on common targets

## Problem

For every prime $p$ let $K_p=\overline{\mathbb F}_p$. Given $g\in K_p[z]$ with $\deg g\ge 2$ and with $g(x+y)\ne g(x)+g(y)$ for some $x,y\in K_p$, write $g_\lambda(z)=g(z)+\lambda$. Question 9.9 asks whether for every $\alpha_1,\alpha_2,\beta\in K_p$ the set
$$
C_g(\alpha_1,\alpha_2;\beta)=
\{\lambda\in K_p : \exists m,n\ge 1,\
g_\lambda^{\circ m}(\alpha_1)=g_\lambda^{\circ n}(\alpha_2)=\beta\}
$$
is infinite. The overbar in equation (9.4.3) applies to the coefficient field, marked points and parameter domain. Section 1.1 makes $m$ and $n$ independently positive integers and the iteration compositional. [Question 9.9 and equation (9.4.3)](https://arxiv.org/pdf/2508.06279v2#page=34) · [§1.1](https://arxiv.org/pdf/2508.06279v2#page=1) · [Journal DOI](https://doi.org/10.1007/s00209-026-04043-2)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Every prime $p$ and $K_p=\overline{\mathbb F}_p$ | $(p : \mathbb N)$ with $[\mathrm{Fact}\ p.\mathrm{Prime}]$ and carrier `AlgebraicClosure (ZMod p)` |
| Polynomial $g\in K_p[z]$ of degree at least two | `g : (AlgebraicClosure (ZMod p))[X]` and `2 ≤ g.natDegree` |
| Nonadditivity on $K_p$ | `¬ ∀ x y, g.eval (x + y) = g.eval x + g.eval y` |
| Every $\alpha_1,\alpha_2,\beta\in K_p$ | Three unrestricted point binders over the algebraic closure |
| Infinitely many parameters in $K_p$ | `Set.Infinite` on the parameter set over the same carrier |
| One parameter for two positive-time hits at $\beta$ | The same `parameter` in both iterates, with `0 < m`, `0 < n` and both equalities to `β` |

## Motivation

The question extends the common-target condition to the full family $g+\lambda$ for arbitrary nonadditive $g$. Table 8 supplies numerical evidence for $g(z)=z^3+z$ in characteristic five with starting points $1,3$ and target $2$. The frozen orbit-phase decomposition above identifies phases with actual iterates and gives the relevant background for locating a hit within a least-period orbit. [§9.4](https://arxiv.org/pdf/2508.06279v2#page=34)

## Gap

On this counterexample, the characteristic-two translations force an empty parameter set. For the same polynomial alone, Question 9.10 has minimum $s=2$ because the empty set is finite and the definition starts at two. The minimum for other nonadditive polynomials and the monomial family of Conjecture 9.1 lie outside this result's scope. [Question 9.10](https://arxiv.org/pdf/2508.06279v2#page=35)

## Route

1. Work over $K=\overline{\mathbb F}_2$. Put $A(z)=z^4+z$ and $g(z)=z+A(z)^3$. The degree of $A$ is four, so $A^3$ is monic of degree twelve and adding $z$ preserves that degree. Take a root $\omega$ of $z^2+z+1$ and choose $t$ with $A(t)=1$ by algebraic closedness. Then $\omega^4=\omega$. Additivity of $A$ gives $A(\omega t)=\omega$ and $A(t+\omega t)=\omega+1$. Since $1,\omega,\omega+1$ all cube to one, $g(t+\omega t)=t+\omega t+1$ while $g(t)+g(\omega t)=t+\omega t$. This supplies an explicit witness to nonadditivity.
2. For any $c\in\{0,1,\omega,\omega+1\}$ one has $c^4=c$. Additivity of fourth powers in characteristic two gives $A(z+c)=A(z)$ and hence $g_\lambda(z+c)=g_\lambda(z)+c$ for every $\lambda\in K$. This commutation with translation holds for all iterates.
3. Suppose $g_\lambda^{\circ m}(0)=\omega=g_\lambda^{\circ n}(1)$ for positive $m,n$. The second equality gives $g_\lambda^{\circ n}(0)=\omega+1$ by translation by $1$. Translation by $\omega$ gives $g_\lambda^{\circ 2m}(0)=\omega+\omega=0$, so $0$ has a positive least period $D$.
4. For either hit $c\in\{\omega,\omega+1\}$, take the residue $r$ of its hit time modulo $D$. Since $c\ne0$, one has $0<r<D$. Now $0=g_\lambda^{\circ(D-r)}(c)=g_\lambda^{\circ(D-r)}(0)+c$. Thus $g_\lambda^{\circ(D-r)}(0)=c=g_\lambda^{\circ r}(0)$. Distinct indices below $D$ give distinct iterates of $0$, so $D-r=r$. Both hits would occur at the same index $D/2$ even though $\omega\ne\omega+1$. Therefore $C_g(0,1;\omega)$ is empty.

## Falsifier

A parameter $\lambda\in K$ and positive times $m,n$ satisfying the two hit equalities for this polynomial and marked triple would falsify the empty-set claim. The argument covers all $\lambda$ and all such iterate pairs.

## Evidence

The canonical module address is `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.lean`. Its public mathematical interface is `AsgarliGhiocaCommonTargetRefutation.claim : Prop` and `AsgarliGhiocaCommonTargetRefutation.result : ¬ claim`. The proof of `result` uses the empty-set argument to contradict the existence of a member of the claimed infinite set. Degree, nonadditivity, iterate translations and the least-period argument occur in private helpers. The scoped answer to Question 9.10 follows from the counterexample in prose.

## Triage

Theorem, Tier 1, open-problem-resolution admission under #41668. The designated result GID is `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.result`. The counterexample uses the certified-instance refutation of `claim` by `result`. [Issue #41668](https://github.com/the-omega-institute/trureturing/issues/41668)

## ASSUMED-UNVERIFIED

Literature completeness and independent priority remain unverified. The bounded search identified no independent resolution in the sources checked. [Issue #41668](https://github.com/the-omega-institute/trureturing/issues/41668)
