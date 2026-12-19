---
slug: loczi-ketcheson-2026-periodic-dispersion-coefficient
bibkey: locziketcheson2026effective
doi: 10.48550/arXiv.2612.25594
url: https://arxiv.org/abs/2612.25594v1
triage: theorem
motivation_gids:
  - D5/S3/Analysis/LocziPeriodicDispersion.result
---

# The Lóczi–Ketcheson second dispersion coefficient bound

## Problem

Conjecture 11.14 states, “For all positive, 1-periodic $L$ and $\rho$, we
have $r_2\leq\tfrac25 r_1^2$.” The acoustic identification in Theorem 11.9
has the positive continuous one-periodic hypotheses. This dossier treats that
full classical class. [Conjecture 11.14](https://arxiv.org/html/2612.25594v1#S11.Thmthm14) ·
[Theorem 11.9](https://arxiv.org/html/2612.25594v1#S11.Thmthm9) ·
[Issue #45671](https://github.com/the-omega-institute/trureturing/issues/45671)

| Source clause | Lean counterpart |
| --- | --- |
| Positive continuous density in normalized string coordinate | The function $w\colon\mathbb R\to\mathbb R$, with `hw`, `hwpos` and `hwmass`. |
| Classical, zero-mean one-periodic potential | The function $v$, with `hvper` and `hvmean`. |
| $-v''=w-1$ | `hv` and `hp` identify $v'=p$ and $p'=1-w$ everywhere. Differentiating periodicity twice shows that $w$ is one-periodic. |
| $A=\int_0^1(v')^2$, $B=\int_0^1v^2$, $C=\int_0^1wv^2$ | The literal interval integrals in `hr₁` and `hr₂`. |
| $r_1=-A$, $r_2=2A^2-3B-C$ | The equalities `hr₁` and `hr₂`, attributed to Remark 13.5. |
| $r_2\leq\tfrac25r_1^2$ | The conclusion of `result` for every input satisfying these clauses. |

Write $\bar L=\int_0^1 L$ and $\bar\rho=\int_0^1\rho$. The map
$\zeta(y)=\bar L^{-1}\int_0^y L$ has positive derivative $L(y)/\bar L$
and satisfies $\zeta(y+1)=\zeta(y)+1$. Its inverse is defined on the whole
line, since the map is strictly increasing and has unbounded range in both
directions. The composition of $\bar L\rho/(\bar\rho L)$ with this
inverse gives $w$. The change of variables cancels $\bar L/L$ and yields
$\int_0^1 w\,d\zeta=\bar\rho^{-1}\int_0^1\rho\,dy=1$. Conversely,
$L=1$ and $\rho=w$ realize every positive continuous one-periodic
density of unit mass. [Remark 13.5](https://arxiv.org/html/2612.25594v1#S13.Thmthm5)

A continuous periodic function of mean zero has a periodic primitive. Subtract
the primitive's mean to give it mean zero. Applying this construction twice
to $1-w$ produces $p$ and $v$. Any two such potentials have an affine
difference. Periodicity removes the slope and the mean fixes the constant.

## Motivation

The bound limits the fourth-order term of the acoustic dispersion ratio by
the square of its second-order term. Theorem 11.9 identifies the coefficient
interpretation and Remark 13.5 supplies the normalized formulas used by the
theorem. [Literature note](../Library/Analysis/locziketcheson2026effective.md)

## Gap

The source proves the two-layer case, the range $r_1\leq-1/48$, and the
moderate-contrast range $\|w-1\|_2^2\leq5$. The unrestricted argument needs
an estimate of $A^2$ by $5B$ that is uniform in the density. No dispersion
or contrast threshold enters the theorem.

## Route

For any $t\geq0$ put $G=5v^2-2t p^2+t^2$. On an interval $(a,b)$ where
$p>0$ and $p(a)=0$, set $m=v(a)$ and $q=\sqrt{2(v-m)}$. The derivative of
$p^2-2v$ is $2p(p'-1)\leq0$, so $0<p\leq q$ inside the interval. It
follows that $0<q'=p/q\leq 1$. The polynomial
$$
P(s)=(5m^2+t^2)s+(5m-2t)s^3/3+s^5/4
$$
has derivative $5(m+s^2/2)^2-2ts^2+t^2$. The difference
$G-(P\circ q)'$ is
$$
(5v^2+t^2)(1-p/q)+2tp(q-p)\geq0.
$$
The primitive of $G$ minus $P(q)$ therefore increases up to the endpoints,
where both terms are continuous. Its lower bound for the interval integral
is $P(q(b))$, nonnegative because
$$
P(s)=5s(m+s^2/6)^2+s(t-s^2/3)^2.
$$
Reflection treats $p<0$ using the zero at the right endpoint.

Choose a full period from a zero of $p$, which exists by Rolle's theorem.
At a zero of $p$, $G\geq0$. If the full-period integral were negative, a
small positive constant added to $G$ would preserve its sign. A primitive
of the perturbed integrand attains its minimum over the period's compact
zero set to the right of the starting point. The primitive increases in a
left neighborhood of that minimum, so no zero lies immediately to its left.
The last preceding zero then delimits a sign interval. Its integral is
strictly positive after the perturbation, contradicting the minimum. This
argument includes accumulation of turning points. Setting $t=A$ over the
unit period gives $A^2\leq5B$.

Integration by parts and the zero mean of $v$ give $A=\int_0^1 wv$. Since
the mass of $w$ is one, $C-A^2=\int_0^1 w(v-A)^2\geq0$. Hence
$2A^2-3B-C\leq\tfrac25 A^2$. The variance is positive for any nonconstant
$v$, so in the positive continuous class the coefficient bound is strict
except at $w\equiv 1$.

## Falsifier

A positive continuous one-periodic unit-mass $w$ with a classical potential
and coefficients satisfying Remark 13.5 would refute the claim if
$r_2>\tfrac25r_1^2$. A failure of the identification of these coefficients
with the acoustic branch would affect the source correspondence separately
from the potential inequality.

## Evidence

`D5/S3/Analysis/LocziPeriodicDispersion.result` proves the coefficient
inequality with the two formulas as explicit premises. The live proof
uses the full-period inequality and the weighted variance. The normalized
coordinate change and the identification with the acoustic branch are the
source correspondence. Lean checks the normalized inequality and the
integration-by-parts bridge.

### Coefficient cross-check

In the unit string equation $-u''=\lambda w u$, put $u=e^{t\zeta}F$,
where $t$ is the imaginary Floquet phase. Take a periodic formal expansion
$F=1+\sum_{j\geq1}f_jt^j$ with $\int_0^1 f_j=0$ and set
$\lambda=-t^2+r_1t^4-r_2t^6+\cdots$. Comparing powers in
$-F''-2tF'-t^2F=\lambda w F$ gives $f_1=0$, $f_2=-v$ and $f_3'=2v$.
At order four it gives $-f_4''=3v+wv+r_1w$. The period integral is zero,
so $r_1=-A$. At order six the period integral gives
$r_2=A^2-\int_0^1 w f_4$. The mean of $f_4$ vanishes, so integration by
parts gives $\int_0^1 w f_4=\int_0^1 v(-f_4'')=3B+C-A^2$.
This recovers the two stated formulas at the level of formal coefficient
matching. The acoustic identification and the existence of an expansion are
the literature inputs.

## Triage

This is a Tier 1 question stated explicitly in arXiv v1. The preregistration
compares Amore's periodic-string sum rules, Conca–San Martín–Smaranda–Vanninathan's
dispersion-coefficient work, and Dohnal–Lamacz–Schweizer's dispersive effective
wave equations. Within that checked scope the target paper is the only direct
match for the conjecture. [Issue #45671](https://github.com/the-omega-institute/trureturing/issues/45671)

The bound on $A^2$ requires only the upper curvature constraint and
periodicity. The zero mean enters in the subsequent identification of the
weighted potential mean with the energy.

The constant $2/5$ is sharp even in the positive continuous class. In this
limiting argument let $K(s)=1/12-u(1-u)/2$ for $u=s\bmod1$. Take
$w_\delta=\delta+(1-\delta)\phi_\delta$, where $0<\delta<1/2$ and
$\phi_\delta$ is a nonnegative continuous periodic bump of mass one
supported within circle distance $\delta$ of zero. The potential
$$
v_\delta(x)=\int_{x-1}^x K(x-y)w_\delta(y)\,dy
$$
has zero mean by periodicity and the zero mean of $K$. Differentiating the
moving-boundary integral once cancels the endpoints because $K(0)=K(1)$.
Differentiating again gives $1-w_\delta(x)$ because the interior second
derivative is one and the one-sided endpoint slopes differ by one.
Uniform continuity of $K$ gives uniform convergence $v_\delta\to K$.
Concentration and the mean identity then give $A\to K(0)=1/12$ and
$C\to K(0)^2=1/144$, while $B\to\int_0^1 K^2=1/720$. The two formulas
give $r_2\to1/360$ and $r_2/r_1^2\to2/5$. This limiting argument is a
prose consequence and the Lean theorem is the unrestricted upper bound.

## ASSUMED-UNVERIFIED

The acoustic Bloch coefficient derivation in Remark 13.5 is a literature
input. The classical correspondence here does not extend the theorem to
discontinuous coefficients or distributional potentials. The reported
unavailable 2009 publisher text remains outside the checked literature scope.
