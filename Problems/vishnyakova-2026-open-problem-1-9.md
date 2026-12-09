---
slug: vishnyakova-2026-open-problem-1-9
bibkey: vishnyakova2026polynomially
doi: 10.48550/arXiv.2608.03723
triage: theorem
motivation_gids:
  - D5/S3/Zeros/PochhammerDeformation/LinearFactor.linear_factor_preserves_unit_interval
  - D5/S3/Zeros/PochhammerDeformation/QuadraticInterval.lOp_definition
---

# Vishnyakova Open Problem 1.9

## Problem

A. Vishnyakova, *Polynomially Deformed Normalized Pochhammer Sequences Having Generating Functions With Only Real Non-positive Zeros*, arXiv:2608.03723v1, §1, [Open Problem 1.9](https://arxiv.org/html/2608.03723v1#S1.count9), asks whether for $a>0$ and $P_1,P_2\in\mathbb R[x]$ such that both $\mathcal L_a(P_1)$ and $\mathcal L_a(P_2)$ “have only real zeros lying in the segment $[-1,0]$”, the polynomial $\mathcal L_a(P_1\cdot P_2)$ also has only real zeros lying in that segment.

Definition 1.4, equation (8), sends the normalized falling basis $x^{\underline k}/(a)_k$ to $x^k$, including $k=0$. The source root condition is read for nonzero polynomials. The transform is injective for $a>0$, so this is equivalent to requiring the original polynomials to be nonzero.

| Source clause | Lean correspondence |
|---|---|
| Every real $a>0$ | a : ℝ, ha : 0 < a |
| Arbitrary real polynomial factors | f g : ℝ[X], hf : f ≠ 0, hg : g ≠ 0 |
| Definition 1.4 | QuadraticInterval.lOp and lOp_definition |
| Both transformed factors have only real roots in $[-1,0]$ | hF, hG using QuadraticInterval.RealRootsInUnitInterval |
| Product uses ordinary polynomial multiplication | lOp a (f * g) |
| Output roots real and in the same closed interval | lOp a (f * g) ≠ 0 ∧ RealRootsInUnitInterval (lOp a (f * g)) |

The predicate reads every root of the complex scalar extension, requiring imaginary part zero and real part between -1 and 0 inclusive.

## Motivation

[Issue #42378](https://github.com/the-omega-institute/trureturing/issues/42378) selects this unrestricted two-factor result, extending the frozen one-linear-factor preservation theorem. It also supplies the interval premise for the [generating-numerator question](karp-vishnyakova-2025-open-problem-2.md).

## Gap

The inspected v1 identifies the all-positive-parameter analogue of Theorem D as open. The preregistration reports exact-problem and identifier searches without a full two-factor settlement in the project. The classical $a=1$ result of Wagner and the frozen LinearFactor result are antecedents. The novelty claim is limited to the full two-factor positive-parameter statement within the reported search scope.

## Route

1. ProductIdentity.lOp_mul and star_eq_sum_min give the weighted derivative identity for $P=L_a(f)$ and $Q=L_a(g)$,
$$
L_a(fg)=\sum_{k=0}^{\min(\deg P,\deg Q)}
\frac{[x(1+x)]^k}{k!(a)_k}P^{(k)}Q^{(k)}.
$$
2. NegativeKernel.roots_H establishes strictly negative real roots for the kernel with coefficients $k!\binom dk\binom ek/(a)_k$ for arbitrary natural degrees $d,e$. For $d\le e$, the proof uses the derivative of $x^{a+d-1}(1-x)^e$ and Rolle's theorem, with symmetry for the other order.
3. HalfPlanePolarization.coeff_diagonal identifies the diagonal coefficients. The two-group polarization theorem sum_mul_esymm_ne_zero_of_nonpos_real_roots excludes zero of the symmetric sum for arbitrary multisets in the open right half-plane when the collapsed polynomial has only nonpositive real zeros.
4. For any complex $t$ outside $[-1,0]$, TwoFactor's private exists_scale chooses $b$ with $b^2=t(1+t)$ and positive real part of $b/(t-r)$ for every real $r\in[-1,0]$. Expand the transformed derivative product using the two root multisets. Neither factor evaluation vanishes and the polarized sum is nonzero. Injectivity gives the nonzero product and rules out any root outside the segment.

## Falsifier

An admissible positive $a$ and nonzero real factors with both transformed root multisets contained in $[-1,0]$ and an output root outside it would refute the statement. A change to the normalized falling basis, the interval endpoints, the allowed degrees, or the multiplicity convention would invalidate the mapping. The endpoint includes constants, repeated roots, and both closed endpoints.

## Evidence

The source owner is D5/S3/Zeros/PochhammerDeformation/TwoFactor.lean, declaration lOp_mul_preserves_unit_interval. The scoped production report validated the endpoint's source-equivalence registration with an open continuation in `Reg/D5/S3/Zeros/PochhammerDeformation/TwoFactor.lean`.

## Triage

Theorem, frozen under open-problem-resolution (#42378, Proved). The resolution claim is attached to the owning TwoFactor Scribe Describe node. Thirteen supporting registrations are pending under #42410. [Golden/Frozen/state/D5/S3/Zeros/PochhammerDeformation/TwoFactor.lean.json](../Golden/Frozen/state/D5/S3/Zeros/PochhammerDeformation/TwoFactor.lean.json) · [#42410](https://github.com/the-omega-institute/trureturing/issues/42410)

## ASSUMED-UNVERIFIED

The bounded literature screen reported in #42378 does not establish worldwide priority. Subsequent versions and literature beyond the screen remain unverified.

