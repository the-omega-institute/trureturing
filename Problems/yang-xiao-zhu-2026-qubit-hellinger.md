---
slug: yang-xiao-zhu-2026-qubit-hellinger
bibkey: yang2026sharp
doi: 10.48550/arXiv.2611.17288
url: https://arxiv.org/abs/2611.17288v1
triage: theorem
motivation_gids:
  - D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.qubit_design_hellinger
---

# Nonoptimality of the higher-order qubit Hellinger coefficient

## Problem

Yang, Xiao and Zhu ask immediately after Eq. (65) whether their bound is
optimal for \(k>2\). In the qubit case, Proposition 13 gives
\(H^2\ge\epsilon/3\) whenever \(k\ge3\) and \(t\ge2k-1\).
For every finite, positively weighted exact complex projective qubit
\(t\)-design of strength \(t\ge4\), its single-copy POVM
\(M_i=2w_i\phi_i\), and every pair of pure states, the preregistered
conclusion holds with \(\epsilon=1-\operatorname{tr}(\rho\sigma)\):
\[
H^2(p_\rho,p_\sigma)\ \ge\
\frac{\epsilon(176-13\epsilon)}{480}\ \ge\ \frac{163}{480}\epsilon.
\]
[Issue #35478](https://github.com/the-omega-institute/trureturing/issues/35478) · [Proposition 13](https://arxiv.org/html/2611.17288v1#Thmproposition13) · [Eq. (65)](https://arxiv.org/html/2611.17288v1#S5.E65)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Arbitrary finite outcome labels, strictly positive weights of sum one, and unit complex qubit kets | `[Fintype ι]`, `ExactQubitDesign.positive`, `sum_one`, `unit`, and `QubitVector = Fin 2 → ℂ` |
| Exact design moments at every order \(1\le n\le t\) | `ExactQubitDesign.moment` uses the entrywise tensor power and the permutation average divided by \(n+1\). |
| Source effects and single-copy Born law | `effect` scales the rank-one density by \(2w_i\). `born` takes the real trace of the state density times that effect. `design_effects_sum` and `born_sum` certify normalization. |
| All pure-state pairs, with infidelity from the overlap | Unit kets `x y` and hypotheses `hx hy`. `infidelity` subtracts the real trace overlap from one, and `trace_density_mul` identifies the overlap with squared inner-product modulus. |
| Eq. (50), using the unhalved squared Hellinger distance | `hellingerSq` is the finite sum of squared square-root differences. |
| Uniform improvement and nonlinear bound | The two conjuncts of `qubit_design_hellinger` retain both bounds at \(t\ge4\). |
| Full higher-order qubit range of Proposition 13 | `higher_order_guarantee` assumes \(3\le k\) and \(2k-1\le t\), proves the bound at \(1/3+1/160\), and retains the two Born normalizations. |

## Motivation

For \(d=2\) and \(k\ge3\), the rising factorial \((d-2)_{k-1}\) in
Eq. (64) vanishes. The coefficient \(163/480=1/3+1/160\) is strictly
larger throughout the preregistered qubit range. [Eq. (64)](https://arxiv.org/html/2611.17288v1#S5.E64)

## Gap

Proposition 13 supplies the baseline coefficient. The improvement uses
a pointwise inequality that includes zero Born masses and derives its
weighted moments from the original tensor equation.

## Route

Set \(X=\rho-\sigma\), \(Y=\rho+\sigma-I\),
\(B_i=\operatorname{tr}(X\phi_i)\), and \(v_i=\operatorname{tr}(Y\phi_i)\).
The Born masses are \(w_i(1+v_i\pm B_i)\).
The unweighted squared Hellinger term is at least
\(B_i^2(1-v_i+v_i^2/2)+B_i^4/32\). For the fourth moment, each transport
between equal-weight words splits into independent bijections on the zero
and one positions. At weight \(h\) this gives \(h!(4-h)!\) transports.
Pair the resulting projector entries with \(X,Y,I\), using
\(X^2=\epsilon I\), \(Y^2=(1-\epsilon)I\), and \(XY=-YX\).
The weighted moments of \(B^2,B^2v,B^2v^2,B^4\) are
\(\epsilon/3,0,\epsilon(1-\epsilon)/15,\epsilon^2/5\) respectively.
The resulting polynomial exceeds the linear bound by
\(13\epsilon(1-\epsilon)/480\).

## Falsifier

A finite exact design with all source hypotheses and a unit pure-state
pair violating the polynomial bound would falsify the result.
The strength-five design used to check these hypotheses has forty
labels. Its radial quadrature is crossed with the eight roots of unity,
including all labels at the two radial endpoints. Orthogonal basis
kets attain infidelity one and satisfy the bound at the minimum
higher-order strength.

## Evidence

Scoped Lean compilation and the compiled declaration report cover the
five Lean modules. The principal bound and the higher-order theorem
use `Classical.choice`, `Quot.sound`, and `propext`. The standalone
Lean witness checks normalization, positivity, and all five exact
moments, and applies the higher-order theorem at \(k=3,t=5\).
The five Blueprint mirrors were emitted and checked. Source-bound
escape registrations remain unfinished under §3.9.
[Audit exception #36182](https://github.com/the-omega-institute/trureturing/issues/36182)

## Triage

The preregistered nonoptimality claim is proved by
`D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.qubit_design_hellinger`.

### What the settlement shows

The fourth-moment identity and quartic pointwise term yield a uniform
linear gain of \(1/160\) in the source coefficient, with a polynomial
gain for interior infidelities. Fourth-order exactness already suffices,
so the improvement covers every qubit design in Proposition 13's
higher-order range with the same POVM and distance. The exact optimal
coefficient and the higher-dimensional sharpness question remain open
here.

## ASSUMED-UNVERIFIED

Literature completeness and publication priority remain unverified.
The preregistration records a bounded screen of indexed literature,
the companion work, and repository issues and pull requests.
[Issue #35478](https://github.com/the-omega-institute/trureturing/issues/35478)
