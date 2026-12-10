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

1. Work over $K=\overline{\mathbb F}_2$. Put $A(z)=z^4+z$ and $g(z)=z+A(z)^3$. The degree of $A$ is four, so $A^3$ is monic of degree twelve and adding $z$ preserves that degree. Take a root $\omega$ of $z^2+z+1$ and choose $t$ with $A(t)=1$ by algebraic closedness. Then $\omega^4=\omega$, so $A(\omega t)=\omega^4t^4+\omega t=\omega A(t)=\omega$. Additivity of $A$ in characteristic two gives $A(t+\omega t)=A(t)+A(\omega t)=\omega+1$. Since $1,\omega,\omega+1$ all cube to one, $g(t+\omega t)=t+\omega t+1$ while $g(t)+g(\omega t)=t+\omega t$. This supplies an explicit witness to nonadditivity.
2. For any $c\in\{0,1,\omega,\omega+1\}$ one has $c^4=c$. Additivity of fourth powers in characteristic two gives $A(z+c)=A(z)$ and hence $g_\lambda(z+c)=g_\lambda(z)+c$ for every $\lambda\in K$. This commutation with translation holds for all iterates.
3. Suppose $g_\lambda^{\circ m}(0)=\omega=g_\lambda^{\circ n}(1)$ for positive $m,n$. The second equality gives $g_\lambda^{\circ n}(0)=\omega+1$ by translation by $1$. Translation by $\omega$ gives $g_\lambda^{\circ 2m}(0)=\omega+\omega=0$, so $0$ has a positive least period $D$.
4. Write $f=g_\lambda$ and let $H$ consist of the $c\in K$ for which translation by $c$ commutes with every iterate of $f$ and $f^{\circ i}(0)=c$ for some $i\ge0$. The identity belongs to $H$ by taking $i=0$. If $a,b\in H$ are hit at times $i,j$, then $f^{\circ(i+j)}(0)=f^{\circ i}(b)=f^{\circ i}(0)+b=a+b$, and the translation by $a+b$ commutes with the iterates as a composition of two maps that each commute with every iterate. In characteristic two, $-c=c$, so $H$ is an additive subgroup of $K$.
5. Let $\rho(c)$ be the residue of the first hit time of $c$ in $\mathbb Z/D\mathbb Z$ (`ZMod D` in Lean). The least period $D$ implies that two times give the same orbit point exactly when they are congruent modulo $D$. Thus any hit time gives the same residue, and $\rho$ is injective. The hit at time $i+j$ gives $\rho(a+b)=\rho(a)+\rho(b)$, with $\rho(0)=0$. This embeds $H$ as an additive subgroup of the cyclic index group and in particular makes $H$ finite.
6. Because $c+c=0$ in $K$, every image $\rho(c)$ is killed by doubling. The cyclic two-torsion subgroup $\{r\in\mathbb Z/D\mathbb Z:2r=0\}$ has at most two elements. In representatives $0\le r<D$, the only possibilities are $r=0$ and, when $D$ is even, $r=D/2$. The assumed hits give $\omega,\omega+1\in H$, and their sum is $1$. Along with $0$ these give four distinct directions, since $\omega$ is neither $0$ nor $1$. This contradicts the bound on the image of the injection, so $C_g(0,1;\omega)$ is empty.

## Falsifier

A parameter $\lambda\in K$ and positive times $m,n$ satisfying the two hit equalities for this polynomial and marked triple would falsify the empty-set claim. The argument covers all $\lambda$ and all such iterate pairs.

## Evidence

The canonical module address is `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.lean`. Its public mathematical interface is `AsgarliGhiocaCommonTargetRefutation.claim : Prop` and `AsgarliGhiocaCommonTargetRefutation.result : ¬ claim`. In this canonical module, private helpers establish the degree, nonadditivity and iterate translations, then construct the orbit translation subgroup and its injective return-index homomorphism. The cyclic two-torsion bound and the four forced directions give the empty-set argument that contradicts the existence of a member of the claimed infinite set. The scoped answer to Question 9.10 follows from the counterexample in prose. [Prospective proof registration](https://github.com/the-omega-institute/trureturing/issues/41668#issuecomment-7509768972)

## Triage

Theorem, Tier 1, with `escape-witness` admission. The designated result GID is `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.result`. The counterexample uses the certified-instance refutation of `claim` by `result`. [Prospective escape witness](https://github.com/the-omega-institute/trureturing/issues/41668#issuecomment-7509768972)

## ASSUMED-UNVERIFIED

Literature completeness and independent priority remain unverified. The bounded search identified no independent resolution in the sources checked. [Issue #41668](https://github.com/the-omega-institute/trureturing/issues/41668)
