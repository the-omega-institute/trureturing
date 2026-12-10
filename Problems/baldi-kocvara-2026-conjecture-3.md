---
slug: baldi-kocvara-2026-conjecture-3
bibkey: baldikocvara2026conjectures
doi: 10.48550/arXiv.2612.07255
url: https://arxiv.org/abs/2612.07255v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/ParriloHierarchy.K_closed
---

# Baldi–Kočvara Conjecture 3

## Problem

Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, arXiv:2612.07255v1, §2.4, p. 8, Conjecture 3:

> For $\varepsilon > 0$, consider a one-parameter family of polynomials $f^{(\varepsilon)}$, nonnegative on $S(g)$ and satisfying the BHC, such that $\lim_{\varepsilon\to0}\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)=+\infty$. Then there exists $a>0$ depending on the family such that $\operatorname{sosdeg}_g(f^{(\varepsilon)})=O(\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)^a)$ as $\varepsilon\to0$.

[Version 1 primary text](https://arxiv.org/pdf/2612.07255v1#page=8). See the [Library note](../Library/Algebra/baldikocvara2026conjectures.md) for the precise definitions in §2.1, pp. 3–5.

The assertion quantifies over fixed generator tuples and one-parameter polynomial families. Even restricting to Archimedean $Q(g)$ and nonempty $S(g)$, the conclusion requires one exponent $a>0$, one constant $C>0$ and one radius $r>0$, all permitted to depend on the family, so that for every $0<\varepsilon<r$ the least full weighted SOS degree is at most $C\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)^a$. The source supplies no regularity condition on the family as a function of the parameter. The subsequent numerical exponent conjectures are separate assertions.

## Motivation

Quantitative positivity certificates connect polynomial geometry to degree requirements in the moment-SOS hierarchy. The closedness of a native polynomial SOS level in `D5/S3/QuadraticForms/ParriloHierarchy.K_closed` supplies a related motivation for examining the fixed-degree limit of polynomial certificates. In the Putinar setting the degree is attached to each full weighted product, and the key issue is whether conditioning at the feasible zeros can alone control the degree required elsewhere on the feasible set.

## Gap

Conjecture 3 proposes to control degree by the normalized BHC margin along every family with diverging conditioning. A local margin at a unique nondegenerate feasible zero can be separated from the behavior near another face. The versioned source, adjacent degree-obstruction literature, and bounded issue and repository checks are recorded in [issue #41712](https://github.com/the-omega-institute/trureturing/issues/41712). The search found no exact prior resolution in its stated scope.

## Route

Use a single fixed generator triple
$$
g=(1-x^2,1-y^2,z(1-z)),\qquad S(g)=[-1,1]^2\times[0,1].
$$
For real positive $\varepsilon,\delta$ set
$$
F_{\varepsilon,\delta}=\varepsilon(1-z)^2(x^2+y^2)+z(1-z)+z^2((1-x^2)(1-y^2)+\delta).
$$
The ball polynomial $3-x^2-y^2-z^2=(1-z)^2+g_1+g_2+2g_3$ lies in $Q(g)$ and has compact nonnegative superlevel set. The box is nonempty. The summands of $F$ are nonnegative there, and the unique feasible zero is the origin.

At the origin only the third generator is active. The unique admissible subset is the singleton third index, its gradient is $(0,0,1)$, and its unique positive multiplier is one. The tangent Lagrangian Hessian is $2\varepsilon I_2$. The inactive slacks and smallest singular value are each one. Writing $L=\|F_{\varepsilon,\delta}\|_1$, direct collection gives
$$
L=6\varepsilon+2|\varepsilon-1|+2+\delta,\qquad
\beta_{\mathrm{BHC}}=\frac{\min(1,2\varepsilon)}{L}.
$$
For $0<\varepsilon\le 1/2$ and $\delta>0$,
$$
\kappa_{\mathrm{BHC}}=\frac{4+4\varepsilon+\delta}{2\varepsilon}.
$$
If also $\delta\le1$, then $2/\varepsilon\le\kappa_{\mathrm{BHC}}\le4/\varepsilon$.
All minimum and maximum value sets used for this margin are nonempty. A positive shift admits a finite genuine SOS certificate by a weighted geometric-sum identity on the square and lifting that certificate by multiplication by $z^2$.

On the face $z=1$ every degree-$d$ Putinar certificate restricts to a decomposition of $(1-x^2)(1-y^2)+\delta$ by globally nonnegative coefficients with all three full summands of degree at most $d$. At shift zero the mixed derivative of the product at $(1,1)$ is four. The mixed derivatives of all three terms of any such decomposition would vanish, by the face vanishing and global nonnegativity of the coefficients.

At fixed $d$, choose nodes $i/(2(d+1))$, $0\le i\le d$, in each coordinate. The value vectors of the three nonnegative coefficients for shifts at most one have all entries in $[0,3]$. On the grid, polynomials of degree at most $d$ are determined by their evaluations, and a finite-dimensional linear reconstruction supplies a common subsequential polynomial limit with each weighted degree cap preserved. Pointwise limits preserve global nonnegativity. Consequently, for each natural $d$ there is a real $\eta_d>0$ such that every $0<\delta<\eta_d$ excludes all such decompositions.

For every natural $n$ choose the threshold at cap $2^n$ and put $\delta_n=\min(1,\eta_{2^n})/2$. Define $n(\varepsilon)=\max(1,\lceil1/\varepsilon\rceil)$ using natural ceiling and fix the one-parameter family $f^{(\varepsilon)}=F_{\varepsilon,\delta_{n(\varepsilon)}}$. Its least certificate degree exceeds $2^{n(\varepsilon)}$ and its conditioning tends to infinity. Along $\varepsilon=1/n$ for integers $n\ge2$, conditioning is at most $4n$. For every $a,C,r>0$ choose $n$ large enough that $1/n<r$ and $2^n>C(4n)^a$. This gives
$$
0<\varepsilon<r,\qquad C\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)^a<\operatorname{sosdeg}_g(f^{(\varepsilon)}).
$$

## Falsifier

A single fixed family satisfying all hypotheses and the quantified strict violation for every triple $a,C,r>0$ refutes the published family-wide assertion. The witness above includes all positive real parameters, actual finite SOS degrees, exact normalized BHC values, a right-sided limit to infinity, and strict violations at arbitrarily small positive parameters.

## Evidence

- `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.no_square_product_decomposition` establishes the zero-shift obstruction even for globally nonnegative coefficient polynomials.
- `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.fixed_degree_obstruction` establishes the positive-shift exclusion for every fixed natural cap.
- `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.restrict_certificate_at_one` establishes the weighted-degree-preserving face restriction.
- `D5/S3/QuadraticForms/PutinarDegree/BoxFiniteCertificate.box_family_has_finite_certificate` establishes finite SOS certificates for ε ≥ 0 and δ > 0.
- `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_boundary_hessian` and `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_eq` establish the source BHC and conditioning for every positive pair.
- `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_generators_archimedean`, `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_degree_is_least`, and `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_kappa_tendsto` supply the Archimedean, least-degree and limit clauses.
- `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.box_counterexample_exceeds_power` gives the strict violation with its three arbitrary positive bounds. The declaration `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.exists_certificate_bound_of_is_big_o` derives an eventual certificate bound from the ordinary norm-based right-sided big-O.
- `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.baldi_kocvara_conjecture_3_counterexample` combines the hypotheses and the negated big-O conclusion in one theorem. The closed implication `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.claim` specializes the published assertion to this fixed family, and `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.result` proves its literal negation.

The current Reg report revalidates the binding for `box_kappa_eq_of_small`. The designated result, `BoxCounterexample.result`, remains exempt from the Reg audit. With two new public support theorems, 52 support audits remain. Details are tracked in [Reg audit issue #41801](https://github.com/the-omega-institute/trureturing/issues/41801).

## Triage

The target is a first-tier named 2026 conjecture. The fixed-dimensional counterexample requires a parameter family and a substantive uniform bound exclusion at every finite degree cap.

### What the settlement shows

The same family can keep the conditioning at its origin on an inverse-parameter scale while forcing the SOS degree on its opposite face to exceed every power of that scale. For the precise refutation see `D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.result`. Finite degree at each positive parameter and the exact margin formulas survive, as established in the declarations listed under Evidence.

The source's Conjecture 1 also includes global growth information. At $(1,1,1)$ the family evaluates to $\delta$ and the squared distance to its sole feasible zero is three, so a bound $F\ge\gamma\|\cdot\|_2^2$ on the box must satisfy $\gamma\le\delta/3$ by substitution. A bound using additional global invariants, or one restricted to suitable regular families, is a separate question. The choice-based parameterization establishes the unrestricted family refutation. Continuity, analyticity and semialgebraicity of this choice are outside the proved scope. Conjecture 2 and the optimal exponents for the named numerical families in the sentence following Conjecture 3 remain separate questions.

## ASSUMED-UNVERIFIED

Worldwide priority, completeness of the literature search, any subsequent source revision, and the existence of refinements for regular parameterizations are unverified. No optimal quantitative rate for the positive square-shift obstruction is asserted by the compactness argument.
