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
have $r_2\leq\tfrac25 r_1^2$.” Remark 2.3 admits positive one-periodic
piecewise-continuous coefficients bounded above and away from zero. The
paragraph after Theorem 11.9 explains that its proof uses boundedness of
$L,\rho,1/L,1/\rho$ and explicitly includes layered media.
[Conjecture 11.14](https://arxiv.org/html/2612.25594v1#S11.Thmthm14) ·
[Remark 2.3](https://arxiv.org/html/2612.25594v1#S2.Thmthm3) ·
[Theorem 11.9](https://arxiv.org/html/2612.25594v1#S11.Thmthm9) ·
[Issue #45671](https://github.com/the-omega-institute/trureturing/issues/45671)

| Source clause | Lean counterpart |
| --- | --- |
| Density in the normalized string coordinate | By `hw` and `hwpos`, $w\colon\mathbb R\to\mathbb R$ is locally Lebesgue integrable and positive almost everywhere. By `hvper` and `hv`, $p(1)=p(0)$, so `hp` gives $\int_0^1(1-w)=0$. Local integrability allows subtraction of the integrals, which gives $\int_0^1 w=1$. |
| Zero-mean one-periodic potential | The function $v$, with `hvper` and `hvmean`. |
| $-v''=w-1$ in the primitive sense | By `hv`, $v'=p$ everywhere. By `hp`, $p(b)-p(a)=\int_a^b(1-w)$ for every pair of endpoints. This implies that $p$ is locally absolutely continuous and that $p'=1-w$ almost everywhere. |
| $A=\int_0^1(v')^2$, $B=\int_0^1v^2$, $C=\int_0^1wv^2$ | The literal interval integrals in `hr₁` and `hr₂`. |
| $r_1=-A$, $r_2=2A^2-3B-C$ | The equalities `hr₁` and `hr₂`, attributed to Remark 13.5. |
| $r_2\leq\tfrac25r_1^2$ | The conclusion of `result`, with equality exactly when $w=1$ almost everywhere. |

Write $\bar L=\int_0^1 L$ and $\bar\rho=\int_0^1\rho$. The map
$\zeta(y)=\bar L^{-1}\int_0^y L$ is absolutely continuous on every bounded
interval, has derivative $L/\bar L$ almost everywhere, and satisfies
$\zeta(y+1)=\zeta(y)+1$. The positive lower and finite upper bounds on $L$
give two-sided Lipschitz bounds on $\zeta$. It maps the real line onto
itself, and both $\zeta$ and its inverse preserve null sets. The normalized
density is $w(\zeta)=\bar L\rho(y)/(\bar\rho L(y))$ for $y=\zeta^{-1}(\zeta)$.
It is one-periodic up to null sets, bounded above and away from zero, and
piecewise continuous when the source coefficients are. The substitution
$d\zeta=(L/\bar L)\,dy$ gives
$\int_0^1 w\,d\zeta=\bar\rho^{-1}\int_0^1\rho\,dy=1$. These arguments apply
to bounded measurable coefficients with bounded reciprocals as well.
Conversely, $L=1$ and $\rho=w$ realize every normalized density in the
corresponding bounded class.
[Remark 13.5](https://arxiv.org/html/2612.25594v1#S13.Thmthm5)

For a one-periodic locally integrable unit-mass density, define
$P_0(x)=\int_0^x(1-w)$ and $p=P_0-\int_0^1P_0$. Every period integral of
$1-w$ vanishes, so $p$ is one-periodic, locally absolutely continuous and
has zero mean. Define $V_0(x)=\int_0^x p$ and $v=V_0-\int_0^1V_0$.
Continuity of $p$ gives $v'=p$ everywhere, including at jumps of $w$.
The zero mean of $p$ gives periodicity of $v$. Any two such potentials
have an affine difference. Periodicity removes the slope and the mean
fixes the constant.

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
$p>0$ and $p(a)=0$, set $m=v(a)$ and $q=\sqrt{2(v-m)}$. The primitive law
and positivity give $p(t)-p(s)\leq t-s$ for $s\leq t$. For $x\in(a,b)$,
the point $c=x-p(x)$ lies in $[a,x]$, and $p(s)\geq s-c$ on $[c,x]$.
Integrating gives $v(x)-v(c)\geq p(x)^2/2$. Since the potential is
increasing, $0<p(x)\leq q(x)$ and $0<q'=p/q\leq1$. The polynomial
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

Absolute continuity allows integration by parts using $p'=1-w$ almost
everywhere. The endpoint term vanishes by periodicity of $v$ and $p$.
The zero mean of $v$ then gives $A=\int_0^1 wv$. Since
the mass of $w$ is one, $C-A^2=\int_0^1 w(v-A)^2\geq0$. Hence
$2A^2-3B-C\leq\tfrac25 A^2$. Equality forces the weighted variance to
vanish. Positivity of $w$ almost everywhere makes $v$ constant almost
everywhere on the period, and continuity and periodicity make it constant
everywhere. Its zero mean makes it zero, and the primitive law gives
$w=1$ almost everywhere. Conversely, $w=1$ almost everywhere makes $p$
constant, so periodicity of $v$ forces $p=0$. Then $v=0$ and both
coefficients vanish.

## Falsifier

A locally integrable $w$ positive almost everywhere with a zero-mean
one-periodic potential satisfying the derivative and primitive laws
and coefficients satisfying Remark 13.5 would refute the claim if
$r_2>\tfrac25r_1^2$. A failure of the identification of these coefficients
with the acoustic branch would affect the source correspondence separately
from the potential inequality.

## Evidence

`D5/S3/Analysis/LocziPeriodicDispersion.result` proves the coefficient
inequality with the two formulas as explicit premises. The live proof
uses the full-period inequality and the weighted variance. Lean checks
the normalized inequality, the integration-by-parts bridge and the
equality criterion. The source correspondence uses the coordinate
change above, the acoustic identification of Theorem 11.9 with its stated
bounded-coefficient extension, and the formulas of Remark 13.5. The
coordinate change and the construction of the periodic primitive are
given here as prose arguments.

### Two-layer example

Take $L=1$ and $\rho=w$, with $w=1+\delta$ on the first half-period
and $w=1-\delta$ on the second, for $0<\delta<1$. On $[0,1/2]$ the
potential is $v(x)=\delta(x/4-x^2/2)$. Continue it by
$v(x+1/2)=-v(x)$ and $v(x+1)=v(x)$. The two quadratics match in value
and slope at the interfaces, so $p=v'$ is continuous and piecewise
linear with slope $1-w$ away from the interfaces. Integrating over the
pieces gives the primitive law on every interval, and the half-period
sign change gives $\int_0^1v=0$. Direct integration gives
$A=\delta^2/48$ and $B=C=\delta^2/1920$. Thus
$r_1=-\delta^2/48$ and $r_2=\delta^4/1152-\delta^2/480$, with a strict
gap $\tfrac25 r_1^2-r_2=\delta^2(3-\delta^2)/1440$.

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

The bound on $A^2$ uses the one-sided slope bound and
periodicity. The zero mean enters in the subsequent identification of the
weighted potential mean with the energy.

Applying the argument immediately after Conjecture 11.14 to the proved bound
gives $g_2\geq\tfrac{7}{40}r_1^2\geq0$. The source's safeguard is therefore
never needed for $N\leq5$ in its setting.
[Conjecture 11.14 and the following argument](https://arxiv.org/html/2612.25594v1#S11.Thmthm14)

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

The existence and acoustic identification of the expansion are literature
inputs. Remark 13.5 states the two formulas and omits their analytic
derivation. The coefficient cross-check above is at the level of formal
coefficient matching. The Lean statement assumes the two formulas and
covers locally integrable density functions through the ordinary
primitive law. The reported unavailable 2009 publisher text remains
outside the checked literature scope.
