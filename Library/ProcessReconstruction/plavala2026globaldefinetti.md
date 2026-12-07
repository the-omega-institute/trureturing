---
bibkey: plavala2026globaldefinetti
authors: Martin Plávala
year: 2026
title: Tomography shows that the de Finetti hierarchy is complete for global inequality constraints
doi: 10.48550/arXiv.2612.05103
url: https://arxiv.org/abs/2612.05103v1
claim: "The hierarchy with positive inequalities on the unmeasured tensor factors is complete for constraints affine in one state and polynomial in the other. Section V asks for a finite-level rate and for completeness when both state variables enter polynomially."
strata_touched:
  - D5/S3/Quantum/Tomography/InformationalCompletenessEquivalence
license: citation-only
triage: anchor
---

# Finite records for globally constrained de Finetti hierarchies

Plávala imposes a global inequality on retained copies by requiring it
to survive every positive effect on the remaining tensor factors.
Section V asks for a finite-level rate and for completeness when both
local state variables enter polynomially. The following bounds use
separate permutation symmetry of the two blocks and fixed
informationally complete local measurements. [Primary source §V](https://arxiv.org/html/2612.05103v1#S5)

## Bilateral completeness with finite-level bounds

Suppose a normalized maximal-cone state has separately symmetric
blocks of sizes $n_A,n_B$. Test finitely many signed functionals $F_i$
on $p$ retained copies of $A$ and $q$ retained copies of $B$ with
positive conditional constraints on both remaining blocks.
Expand each $F_i$ in the product measurement effects and let $C_i$
be the largest absolute coefficient in that expansion.

Measure a prefix of $s_j$ copies of each type $j$ and let $r_j=n_j-s_j$
be the number left, with $r_A\ge p$ and $r_B\ge q$. For $k_j$ outcomes
on type $j$, put $V_j=k_j n_j^2/[r_js_j(n_j-1)]$.
For at least one jointly observed prefix, the physical one-copy
conditional states $a,b$ satisfy all signed constraints up to error.
More precisely,
$$
F_i(a^{\otimes p}\otimes b^{\otimes q})\ge -C_i\left[
\frac{p(p-1)}{r_A}+\frac{q(q-1)}{r_B}
+\binom p2V_A+\binom q2V_B+pq\sqrt{V_AV_B}\right].
$$

Conditioned on the two remaining empirical types, separate permutation
symmetry makes the remaining words uniform within the product of
their type classes. Switching to sampling with replacement costs
at most the two collision terms in the displayed bound. The
one-copy conditional probabilities are the mean remaining types.
The variance of each remaining type around its conditional mean
is at most its mean-square discrepancy from the observed prefix
frequencies. Hypergeometric second moments bound that discrepancy.
Expanding the product probability about the conditional means
cancels the first-order term after conditioning. The second-order
terms give the remaining three terms in the bound.

At a half split this gives $O(1/n_A+1/n_B)$ at fixed degrees and
measurement frames. The error estimate applies to a single pair of
physical states for the whole family of constraints. The positive gap
of an infeasible compact product instance gives a finite infeasible
level. Taking limits of feasible levels gives bilateral completeness.
Product powers give the converse. The same proof applies to ordinary
quantum composites with positive semidefinite residual constraints.

## One-sided rate and an exact binary threshold

For the literal one-sided hierarchy with one unmeasured $A$ and
$n_B$ symmetrized copies of $B$, the corresponding error factor is
$q(q-1)/r_B+q\sqrt{V_B}$. The cross term involving the $A$ outcome
and the remaining $B$ type gives the second term. A half split gives
$O(n_B^{-1/2})$.

For a symmetric two-bit payoff with endpoint entries $-A,-B$ and
opposite-bit entry $C$, where $A,B>0$, the $n$-copy coin hierarchy
is feasible exactly when $C\ge\sqrt{AB}\cos(\pi/n)$. The
conditional inequalities are a weighted path recurrence on the
probability per word of each total count. Rescaling by
$(\sqrt{A/B})^j$ at count $j$ gives the ordinary path matrix.
Its positive sine eigenvector proves the threshold and attains
equality. The symmetric example has payoff $1/4-\epsilon$ on
opposite bits and $-1/4-\epsilon$ on equal bits. Every product
coin has expectation $-(u-1/2)^2-\epsilon$. The exact feasibility
threshold at level $n$ is
$$
\epsilon_n=\frac{1-\cos(\pi/n)}{4(1+\cos(\pi/n))}
\sim\frac{\pi^2}{16 n^2}.
$$
This gives a concrete finite gap within the source hierarchy.
The sharp general rate remains open.

The quantitative result uses the exact conditional global
inequalities. Finite de Finetti estimates for local affine
constraints and the quantum bilocal polarization theorem provide
related results. [Zeiss et al.](https://arxiv.org/abs/2601.15184) · [Ligthart and Gross](https://arxiv.org/abs/2212.11299) · [Full proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1421)

## Contact order and finite refutation for binary polynomials

Fix an interior coin bias $a$, an even integer $m\ge2$, and a
polynomial $g$ that is strictly positive on $[0,1]$. For the single
constraint $-(x-a)^m g(x)-\epsilon\ge0$, the largest admissible
$\epsilon$ at level $n$ is $\Theta(n^{-m})$. The retained degree
is fixed and at least $m+\deg g$. The exact product infeasibility
gap is $\epsilon$, so the first infeasible level is of order
$\epsilon^{-1/m}$ as $\epsilon\downarrow0$.

Write $w_j$ for the probability per word with $j$ ones. Testing each
unused word gives a binomial convolution in these weights. With
$\rho=a/(1-a)$, substituting $w_j=\rho^j v_j$ converts the factor
$(x-a)^m$ to the finite difference $\Delta^m v$. The positive
sequence $v_j=1-(j/n)^m/2$ has constant negative $m$-th difference.
This gives the lower bound at the original retained degree, even
when the remaining polynomial factor has signed Bernstein
coefficients.

For the upper bound, adding unit effects and symmetrizing raises
the retained degree so that the remaining factor has positive
Bernstein coefficients. Multiply the resulting count inequalities
by samples of $x^m(1-x)^m$ supported on the unit interval and
sum by parts. The $m$-th derivative is nonnegative near both
endpoints. On the interior the test function is bounded below and
the $m$-th difference is of order $n^{-m}$. The same bound applies
to the original hierarchy by positivity of the unit-effect tests.
This determines the rate throughout the stated single-constraint
family. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1421#issuecomment-7404671086)
