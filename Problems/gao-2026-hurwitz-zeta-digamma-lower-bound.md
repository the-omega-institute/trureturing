---
slug: gao-2026-hurwitz-zeta-digamma-lower-bound
bibkey: gao2026hurwitzdigamma
doi: 10.3390/axioms15080577
url: https://doi.org/10.3390/axioms15080577
triage: theorem
motivation_gids:
  - D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.result
---

# A positive integer counterexample to Gao's Hurwitz zeta lower bound

## Problem

Liwen Gao states Conjecture 2 in §4, p. 10 of *Inequalities for ζ(s) − ψ(1 − s) Related to a Conjecture of Henry*, *Axioms* 15(8) (2026), article 577. For every real \(q>0\), let \(F_q(s)=\zeta(s,q)-\psi(1-s)\) for \(0<s<1\), where \(\zeta(s,q)\) is the classical Hurwitz zeta function and \(\psi\) is the digamma function. Gao conjectures that \(F_q\) is strictly convex and strictly increasing on \((0,1)\), that
\[
s<F_q(s)<F_q(0)+\bigl(F_q(1^-)-F_q(0)\bigr)s
\qquad(0<s<1),
\]
and that the affine upper bound is best possible. [Primary text](https://doi.org/10.3390/axioms15080577)

Write \(L=F_q(1^-)\) and \(C_q(s)=F_q(0)+(L-F_q(0))s\). Best possible means that \(C_q(s)\le a+bs\) throughout \((0,1)\) for every real affine function \(a+bs\) that majorizes \(F_q\) there. Any such majorant dominates both endpoint values by continuity, and affine interpolation gives the pointwise comparison with the chord.

| Source clause | Lean |
| --- | --- |
| Every real \(q>0\) | `∀ q : ℝ, 0 < q →` |
| \(F_q(s)=\zeta(s,q)-\psi(1-s)\) on the real interval | `classicalF q` takes the real part of the difference at real inputs. Both terms are real there. |
| Strict convexity and strict increase | `StrictConvexOn ℝ (Set.Ioo 0 1) (classicalF q)` and `StrictMonoOn (classicalF q) (Set.Ioo 0 1)` |
| Value at zero and finite left limit at one | `classicalF q 0` uses the same defining expression. `∃ L : ℝ` includes `Tendsto (classicalF q) (𝓝[<] (1 : ℝ)) (𝓝 L)`. |
| Both strict inequalities at every interior point | `s < classicalF q s ∧ classicalF q s < classicalF q 0 + (L - classicalF q 0) * s` for every `s ∈ Set.Ioo 0 1` |
| Best possible affine upper bound | For all real `a b`, a weak upper bound `classicalF q s ≤ a + b * s` throughout the interval implies `classicalF q 0 + (L - classicalF q 0) * s ≤ a + b * s` throughout it. |
| Refutation | `result : ¬ claim` |

## Motivation

At \(q=1\), Hurwitz zeta is Riemann zeta. Gao's Conjecture 2 extends the unit-interval problem treated in Theorem 1 and Corollary 1 of the article to a variable Hurwitz parameter. Henry's conjecture and the Gao–Guo preprint concern the \(q=1\) setting. [Gao, §§1 and 4](https://doi.org/10.3390/axioms15080577) · [Henry](https://arxiv.org/abs/2601.00631) · [Gao–Guo](https://arxiv.org/abs/2601.09276v1)

## Gap

The printed extension asserts the lower inequality at every interior point and for every positive real parameter. A single \(q>0\) and \(s\in(0,1)\) with \(F_q(s)\le s\) refutes the conjunction. [Preregistration #43359](https://github.com/the-omega-institute/trureturing/issues/43359)

## Route

For \(q>0\), take \(m=\lceil q\rceil-1\) and \(r=q-m\in(0,1]\). Subtracting the first \(m\) terms from the Hurwitz series at \(r\) gives the classical series at \(q\) for \(\operatorname{Re}s>1\). Holomorphy on \(\mathbb C\setminus\{1\}\) and the identity theorem identify the continued function. In particular, at \(q=m+1\) the continued expression equals \(\zeta(s)-\sum_{j=1}^{m}j^{-s}\) for \(s\ne1\). [DLMF §25.11(i)](https://dlmf.nist.gov/25.11.i) · [DLMF equation 25.11.4](https://dlmf.nist.gov/25.11.E4)

Set \(s=\tfrac12\) and \(m=N^2\) with \(N\) a positive natural number. The digamma term is independent of \(q\), so
\[
F_{1+N^2}(\tfrac12)
=F_1(\tfrac12)-\sum_{j=1}^{N^2}\frac1{\sqrt j}
\le F_1(\tfrac12)-N.
\]
There are \(N^2\) terms, and \(j\le N^2\) gives \(1/\sqrt j\ge1/N\) for each one.

## Falsifier

By the Archimedean property, choose \(N\in\mathbb N\) with \(N>\max\{0,F_1(\tfrac12)-\tfrac12\}\). Then \(q=1+N^2\) is a positive integer and \(F_q(\tfrac12)\le F_1(\tfrac12)-N<\tfrac12\). This reverses the conjectured strict lower inequality at an interior point.

## Evidence

The canonical Lean module defines the full conjunction as `claim : Prop` and proves `result : ¬ claim` using the analytic-continuation bridge, the finite shift at the midpoint and the Archimedean choice. [Lean result](../D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.lean) · [Blueprint](../Blueprint/D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation.md) · [Source note](../Library/Zeros/gao2026hurwitzdigamma.md)

Separate Lean checks for every \(q>0\) verified that \(F_q\) extends continuously to zero via the same defining expression and has a finite left limit at one. Near one, the Hurwitz zeta and \(\psi(1-s)\) terms share the principal part \(1/(s-1)\), which cancels in their difference. The finite value is the limit of the regularized difference from the left. These checks support the endpoint interpretation in `claim`. The canonical theorem `result` proves the negation of the conjunction. [Gao, proof of Corollary 1 and §4](https://doi.org/10.3390/axioms15080577) · [Issue #43359](https://github.com/the-omega-institute/trureturing/issues/43359)

## Triage

- **Refuted.** The universal strict lower bound fails at \(s=\tfrac12\) for positive integers of the form \(1+N^2\) satisfying the stated threshold.
- **Scope.** The refutation settles the conjunction through its lower bound. Strict convexity, strict increase and the strict chord inequality as individual assertions for all \(q>0\) are outside this result. The \(q=1\) case has its own treatment in the cited literature.
- **Prior art.** The shift is classical. The failure for large positive \(q\) also follows from known Hurwitz-zeta asymptotics, since \(\zeta(\tfrac12,q)\sim-2\sqrt q\) as \(q\to+\infty\) and the digamma term at \(s=\tfrac12\) is fixed. [DLMF equation 25.11.4](https://dlmf.nist.gov/25.11.E4) · [Nemes](https://doi.org/10.1098/rspa.2017.0363)

## ASSUMED-UNVERIFIED

The bounded source and citation search recorded in #43359 found no explicit settlement of Gao's named Conjecture 2. Worldwide priority for an explicit refutation or a formalization remains unverified. [Issue #43359](https://github.com/the-omega-institute/trureturing/issues/43359)
